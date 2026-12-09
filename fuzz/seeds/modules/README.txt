Seeds for the `modules` fuzz target, stored as hex text (one input per `.hex` file) so they stay reviewable.
Convert before a campaign: `xxd -r -p <name>.hex > <corpus dir>/<name>`.
Input layout: NUL-separated chunks; chunk 0 is the entry source; later chunks are `path\nsource`, with `lib:` paths
going to the library aliased `@lib`.
