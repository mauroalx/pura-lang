Seeds for the `modules` fuzz target, stored as hex text (one input per `.hex` file) so they stay reviewable.
Convert before a campaign: `xxd -r -p <name>.hex > <corpus dir>/<name>`.
Input layout: NUL-separated chunks; chunk 0 is the entry source; later chunks are `path\nsource`, with `lib:` paths
going to the library aliased `@lib`.
`coll_*` seeds reach the collection forms: literals, index steps and writes, members, iteration views, break and
continue, weak references, generic bodies over collections and a collection-returning import.
`refusal_*` seeds are programs that analyse and lower without a diagnostic and are then refused by the verifier, as
the language contract requires (more cleanup entries in one frame than admitted; a generic instantiation that grows
without bound): the target treats exactly these two refusals as controlled and still fails on any other verifier
error. `limit_cleanup_depth_at_limit` is the accepted side of the cleanup-depth boundary. They are copies of the
conformance programs of the same names under `conformance/runtime/`.
