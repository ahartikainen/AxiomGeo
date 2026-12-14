# AxiomGeo

Lean-first foundations for uncertainty-aware geophysical inverse problems.

This initial campaign contains typed SI dimensions and quantities, linear unit
conversion, dimension-aware affine calibration, exact observation equivalence,
and small reference models for DC, gravity, magnetics, GPR, seismic refraction,
and radiometric decay/count means. The models are idealized, not field-ready solvers.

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
Commit the generated `lake-manifest.json` after reviewing the dependency
resolution to freeze the complete dependency graph for future runs.

## Verification boundaries

The first campaign is a proof candidate until its Lean build and axiom audit
pass. The mathematical models are definitions over real numbers, not verified
native implementations. Algebraic theorems about an analytical formula do not
by themselves establish that the formula solves a governing PDE. Numerical
fixture checks use independent scalar calculations; they do not prove Rust
correspondence or sampling correctness. No L4 or full-physics certification is
claimed.

See `docs/roadmap.md` for the campaign sequence and `docs/research/` for
scientific provenance. The source files use independent definitions and proofs
without embedded literature citations.
