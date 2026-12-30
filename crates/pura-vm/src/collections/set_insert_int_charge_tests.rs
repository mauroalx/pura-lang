//! The flattened `Int`-key set insertion (`table::set_insert_int`) charges exactly the work units, steps and key work of
//! the generic insertion (`table::insert`): the key's pre-walk (one unit), `h(live)·(hk + 1)` units for the search
//! (`hk`, the pre-walk height, is 1 for an `Int` key), then the present or absent continuation (a set's present key: no
//! units; a new key: `2·h(live + 1) + 73` units, plus the compaction or clipped-growth surcharge of its plan).
//!
//! A meter turns units into steps by rounding up per 64 units, so the search units decide the step count only where they
//! carry the total across a 64-unit boundary. For a new key of a plan without surcharge that happens from `live = 986`
//! (`h = 14`) on: `1 + 28 + 28 + 73 = 130` units are 3 steps, the same total without the search units (102) is 2.
//! Smaller sets cannot show a missing search charge through steps, so this test compares the meter's units at every
//! size and the exact step boundary of every new key on sets that grow past that size.

use crate::collections::keys::{avl_height_bound, KeyBudget, MAX_KEY_WORK};
use crate::collections::table::{self, Inserted, Plan};
use crate::collections::tests::reset;
use crate::collections::{CollError, Meter};
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};
use crate::{Limits, StepBudget, StepPolicy};

type Heap = RHeap<HObj>;

/// A budget no single insertion reaches.
const AMPLE: u64 = 1 << 40;

fn new_set(h: &mut Heap) -> Handle {
    let (mut st, l) = (0u64, Limits::default());
    table::new::<Value>(h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}

/// One insertion's observables: `Ok(true)` for a new key, `Ok(false)` for a present one, or the refusal; key work used;
/// meter (units, steps charged); the step counter after it; the change of the heap's bytes and objects; the set's live
/// count.
type Obs = (
    Result<bool, CollError>,
    u64,
    (u64, u64),
    u64,
    i128,
    i64,
    u64,
);

/// Inserts `key` through the flattened path (`flat`) or the generic one, under a finite step budget `budget`.
fn insert(h: &mut Heap, s: &Handle, key: i64, flat: bool, budget: u64) -> Obs {
    let l = Limits {
        steps: StepPolicy::Finite(StepBudget::new(budget).unwrap()),
        ..Limits::default()
    };
    let (bytes, objects) = (h.bytes(), h.live());
    let mut st = 0u64;
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    let mut me = Meter::start(&mut st, &l).unwrap();
    let r = if flat {
        table::set_insert_int(h, s, key, &mut kb, &mut me)
    } else {
        table::insert::<Value>(h, s, Value::Int(key), Value::Unit, &mut kb, &mut me, None)
    };
    let tally = me.tally();
    let r = match r {
        Ok((ins, res)) => {
            assert!(res.is_none(), "no result reservation was asked for");
            Ok(matches!(ins, Inserted::New))
        }
        Err((e, k, v)) => {
            assert!(
                matches!((&k, &v), (Value::Int(x), Value::Unit) if *x == key),
                "the key and value are handed back on refusal"
            );
            Err(e)
        }
    };
    let live = table::body::<Value>(h, s).unwrap().live();
    (
        r,
        kb.used(),
        tally,
        st,
        i128::from(h.bytes()) - i128::from(bytes),
        i64::from(h.live()) - i64::from(objects),
        live,
    )
}

/// Steps a meter charges for `u` units (the base step covers the first 64).
fn steps_for(u: u64) -> u64 {
    1 + u.saturating_sub(1) / 64
}

/// For every set size from 0 to 1199 (two sets of one heap kept identical, one filled through each path), a present key
/// and a new key cost the flattened insertion exactly what they cost the generic one (result, key work, meter units and
/// steps, step counter, change of heap bytes and objects, live count), and the units are the documented sum. For every
/// new key, one step less than the generic insertion's step count refuses the flattened insertion with `StepBudget`,
/// before any change (live count, heap bytes and objects unchanged, key handed back), and exactly that count admits it.
/// Non-vacuity: on more than 200 of these insertions the search units decide the step count (without them it would be
/// one step less), and every new key takes a plan without surcharge, so its units are checked against the sum. (One
/// heap holds both sets: the test build's storage-coverage instrumentation is per thread.)
#[test]
fn set_insert_int_charges_the_generic_search_units_at_every_size_and_at_the_exact_step_boundary() {
    let mut h = RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes: u64::MAX,
    })
    .unwrap();
    let sf = new_set(&mut h);
    let sg = new_set(&mut h);
    let key = |i: i64| i * 7 - 3000;
    let (mut decided, mut in_place, mut grown) = (0u32, 0u32, 0u32);
    for i in 0..1200i64 {
        let live = table::body::<Value>(&h, &sg).unwrap().live();
        assert_eq!(live, i as u64);
        let search = avl_height_bound(live) * 2;
        if i > 0 {
            // A present key (a set's present key changes nothing and charges no continuation units).
            let k = key(i / 2);
            let g = insert(&mut h, &sg, k, false, AMPLE);
            let f = insert(&mut h, &sf, k, true, AMPLE);
            assert_eq!(f, g, "present key at live {live}: flattened vs generic");
            assert_eq!(f.0, Ok(false), "present key at live {live}");
            assert_eq!(f.2 .0, 1 + search, "present key units at live {live}");
        }
        // A new key: the generic insertion first (its exact step count), then the flattened one at one step less (a
        // refusal before any change) and at exactly that count.
        let k = key(i);
        reset();
        let g = insert(&mut h, &sg, k, false, AMPLE);
        let plans = reset().plans;
        assert_eq!(g.0, Ok(true), "new key at live {live}");
        assert_eq!(plans.len(), 1, "one plan per new key");
        let surcharge_free = matches!(plans[0], Plan::None | Plan::Grow(_));
        if surcharge_free {
            assert_eq!(
                g.2 .0,
                1 + search + 2 * avl_height_bound(live + 1) + 73,
                "new key units at live {live} ({:?})",
                plans[0]
            );
        }
        in_place += u32::from(plans[0] == Plan::None);
        grown += u32::from(matches!(plans[0], Plan::Grow(_)));
        let need = g.3;
        assert_eq!(need, g.2 .1, "the step counter holds the steps charged");
        let before = table::body::<Value>(&h, &sf).unwrap().live();
        let refused = insert(&mut h, &sf, k, true, need - 1);
        assert_eq!(
            refused.0,
            Err(CollError::StepBudget),
            "new key at live {live}: the flattened insertion completed below the generic step count {need}"
        );
        assert_eq!(
            (refused.4, refused.5, refused.6),
            (0, 0, before),
            "the refused insertion changed nothing (live {live})"
        );
        let f = insert(&mut h, &sf, k, true, need);
        assert_eq!(
            f, g,
            "new key at live {live}: flattened vs generic at the exact step count"
        );
        if steps_for(g.2 .0) != steps_for(g.2 .0 - search) {
            decided += 1;
        }
    }
    println!("decided={decided} in_place={in_place} grown={grown}");
    // Non-vacuity: the search units decided the step count of new keys (from live 986 on), and both the in-place commit
    // and growth ran.
    assert!(decided > 200, "the search units decide steps ({decided})");
    assert!(
        in_place > 1000 && grown > 5 && in_place + grown == 1200,
        "plans: {in_place} in place, {grown} grown"
    );
    h.release(sf);
    h.release(sg);
    assert_eq!((h.bytes(), h.live()), (0, 0));
}
