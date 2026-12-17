# Comparator configuration

`Challenge.lean` states every result listed in `comparator.json`, with its proof left open. `lake comparator`
checks that the library `VoronoiPercolation` proves each of these statements exactly, using only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## How to verify

`lake comparator` runs its checks in a sandbox and needs Linux with `bwrap` installed. In a fresh workspace,
copy the contents of `../lean/` and put this folder's files beside them (this folder's `lakefile.toml` replaces
the one from `../lean/`). Run `lake build` there first, so that the dependencies are in place, then run:

```bash
lake comparator --config=comparator.json
```

`comparator.json` selects the NanoDa checker bundled with `lake comparator` (`enable_nanoda`), so the ordinary
run already uses it. With `--paranoid`, Lake runs all the bundled checkers, including Lean's kernel in paranoid
mode, Lean4Lean, con-leche and con-ron, on the exported solution.

To use a standalone NanoDa 0.4.32 instead of the bundled one, in a local copy of `comparator.json` omit
`enable_nanoda` and set `"external_kernels": {"nanoda": ["/absolute/path/to/nanoda_bin"]}`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
