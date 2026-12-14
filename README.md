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

Run 49259077913 on commit `f767743bb4ebefa135e9d902c55f4f71f5650554`
passed all 251 theorem axiom records, 45 independent scalar/rational cases,
six gate self-tests, 216 L2 statements and 35 L3 exact-reference statements.
This is the verified baseline, not evidence for the current unbuilt changes.

Campaigns 008-011 add 68 L2 statements (319 total, 284 L2 and 35 L3)
in radial potential physics, two-layer seismic rays, lossless one-dimensional
Maxwell waves and radioactive decay/Poisson statistics. The new proofs await
CI. The 61 benchmark fixtures include independent derivative, conservation,
physical-domain and moment checks. The new physical claims are restricted to
explicitly stated symmetry reductions and assumptions. The radial fields
are not general three-dimensional distributional PDE solutions, the ray
minimum is over the specified planar-interface broken paths, and the plane
wave proof is not a general Maxwell boundary-value solver. The Poisson mass
normalization and first-moment proof targets are infinite-series identities,
not a formal measure-theoretic detector model. The exact-rational L3 pilot
remains unchanged. No native correspondence, floating-point L4 or full-physics
certification is claimed.

See `docs/roadmap.md` for the campaign sequence and `docs/research/` for
scientific provenance. The source files use independent definitions and proofs
without embedded literature citations.
