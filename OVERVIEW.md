# Erdos discrepancy problem

## Formalization Goal

形式化Tao T. The Erdos discrepancy problem[J]. arXiv preprint arXiv:1509.05363, 2015.

## Project Layout (Module Root: `ErdosDiscrepancy`)

- `OVERVIEW.md`: High-level project overview and roadmap.
- `docs/`: Reference papers and mathematical notes (`docs/shared/` is writable by agents for sharing papers and reference notes).
- `src/ErdosDiscrepancy.lean`: Auto-generated umbrella module exporting `ErdosDiscrepancy.Specs.*` and `ErdosDiscrepancy.Impl.*`.
- `src/ErdosDiscrepancy/Specs/`: Shared formal definitions and interface specifications (immutable once published).
- `src/ErdosDiscrepancy/Impl/`: Implementation and proof modules owned by cards (strictly forbidden from importing `Targets.*`).
- `src/Targets/<CardCode>.lean`: Private per-card verification targets (never exported to downstream projects).
- `.deps/<upstream-slug>/`: Read-only view of pinned upstream project dependencies (`OVERVIEW.md` and exported `src/<UpstreamModuleRoot>/**`).
- `notes/<CardCode>.tex`: Per-card mathematical proof notes.
- `test/Test/AxiomAudit.lean`: Auto-generated explicit axiom audit script.
