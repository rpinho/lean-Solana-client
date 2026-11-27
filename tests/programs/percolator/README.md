# tests/programs/percolator

`percolator.so`, `matcher.so`, `oracle_adapter.so`, `reward_module.so`,
`hlp_vault.so`

These sBPF v3 programs were built from Anatoly Yakovenko's
[percolator-lean at 6abfa9e](https://github.com/aeyakovenko/percolator-lean/tree/6abfa9e)
with his [lean-svm compiler at 587ab09](https://github.com/aeyakovenko/lean-svm/tree/587ab09).
Both projects use Apache-2.0. The binaries were copied byte for byte from those
builds. `SHA256SUMS` lists the hashes.

    (cd tests/programs/percolator && sha256sum -c SHA256SUMS)

`tests/percolator.lean` loads these files and the three token program binaries
in `tests/programs/`. See the [test README](../../percolator/README.md) for
the replay and fixture commands.
