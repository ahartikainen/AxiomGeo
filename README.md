# AxiomGeo

Lean-first foundations for uncertainty-aware geophysical inverse problems.

The analytical core contains typed SI dimensions and quantities, linear and
affine unit conversion, dimension-aware affine calibration, exact observation
equivalence and partial identifiability, and small reference models for DC,
gravity, magnetics, GPR, seismic refraction and radiometric decay/count means.
The models are idealized, not field-ready solvers.

## Build and audit

The initial stable toolchain and mathlib tag are pinned in `lean-toolchain` and
`lakefile.toml`. Run from the repository root:

```sh
lake update
lake exe cache get
lake build
lake env lean verification/Audit.lean > axioms.log
python3 verification/check_audit.py axioms.log axiom-receipt.json
python3 benchmarks/check_cases.py
```

The `Lean audit` GitHub Actions workflow can also be started manually, with no
inputs. It produces one consolidated `zip-axiomgeo-audit-*` evidence artifact.
The complete dependency graph is pinned by `lake-manifest.json`. CI checks
all theorem axiom dependencies, scalar/rational cases, audit-gate self-tests,
and the L2 and L3 scope manifests (`verification/campaign-l2.json` and
`verification/campaign-l3.json`). The consolidated archive includes both
campaign receipts if the build and preceding checks succeed.

## Verification boundaries

Campaigns 001 and 002 passed the Lean 4.36.0 audit; run 49211153123
verified 131 theorems across nine conditional analytical L2 groups.
Campaigns 003-005 extend mathematical foundations by 85 L2 statements and
introduce a narrow exact-rational reference L3 pilot of 35 statements.
All 120 new theorems await their kernel build and axiom audit; there are
45 independent scalar/rational benchmark fixtures. The mathematical models
are definitions over real numbers and exact rationals, not verified native
implementations. Algebraic theorems about an analytical formula do not
by themselves establish that the formula solves a governing PDE. Numerical
fixture checks use independent scalar calculations; they do not prove Rust
correspondence or sampling correctness. No L4 or full-physics certification is
claimed.

See `docs/roadmap.md` for the campaign sequence and `docs/research/` for
scientific provenance. The source files use independent definitions and proofs
without embedded literature citations.
