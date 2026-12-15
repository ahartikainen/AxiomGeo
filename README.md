# AxiomGeo

Lean-first foundations for uncertainty-aware geophysical inverse problems.

The analytical core contains typed SI dimensions and quantities, linear and
affine unit conversion, dimension-aware affine calibration, exact observation
equivalence and partial identifiability, and small reference models for DC,
gravity, magnetics, GPR, seismic refraction and radiometric decay/count means.
The models are idealized, not field-ready solvers.

## Full-library verification map

![AxiomGeo verification progress: one circle per scoped work item](docs/progress/progress.svg)

[Full task inventory and proof scopes](docs/progress/progress.md) ·
[Standalone interactive HTML (save and open locally)](docs/progress/progress.html) ·
[Last audited snapshot](docs/progress/progress-snapshot.json)

The map covers the planned field-geophysics library, shared mathematical and
numerical foundations, all major method families, Axiom-family integration,
validation, Rust/Python interfaces and Studio. A circle represents a scoped
work item, not an individual theorem or a weighted fraction of development.
Gray means planned/ungraded, not a completed L0 specification. Dashed circles
mean the current scope is new, changed or no longer declared and awaits an
audit. Blue is L2, amber L3, and green is reserved for L4. L0 and L1 have
separate encodings. The current gates certify only L2/L3; other levels require
appropriate dedicated evidence before promotion. The map shows the last
successful audit's scopes, not a guarantee that every later commit passes.

Every successful Lean audit now includes a regenerated progress snapshot,
SVG, HTML and Markdown inventory in `progress/` within the consolidated
ZIP. The committed README map is refreshed from that evidence without
requiring a new proof run for documentation-only updates. See
[refresh and catalogue instructions](docs/progress/UPDATE.md).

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

The historical audit of campaigns 008-011
([run 49469645888](https://github.com/ahartikainen/AxiomGeo/actions/runs/49469645888),
commit `633f6aba45601dad1cbb1c0862793b37efc3f942`) passed all 319 axiom records,
61 independent benchmark cases and eight gate self-tests, including 284 L2
and 35 exact-reference L3 statements. The verification map above tracks
subsequent successful audits. Campaigns 008-011 cover radial potential physics,
two-layer seismic rays, lossless one-dimensional Maxwell waves and radioactive
decay/Poisson statistics. The 61 benchmark fixtures include independent
derivative, conservation, physical-domain and moment checks. The new physical
claims are restricted to
explicitly stated symmetry reductions and assumptions. The radial fields
are not general three-dimensional distributional PDE solutions, the ray
minimum is over the specified planar-interface broken paths, and the plane
wave proof is not a general Maxwell boundary-value solver. The Poisson mass
normalization and first-moment proof targets are infinite-series identities,
not a formal measure-theoretic detector model. The exact-rational L3 pilot
remains unchanged. No native correspondence, floating-point L4 or full-physics
certification is claimed.

Campaigns 012-015 add 66 pending theorem statements: two-slab directional
resistivity and travel-time ambiguity, rectangular zero-padded convolution
and its adjoint, conditional real-integral midpoint error certificates, and
exact nonsingular 2x2 linear solves with real residual bounds. The new exact
rational references are scoped L3 candidates, not general sparse/PDE solvers.
The last successful audit (#9, run 49520451174) still covers 319 statements.
Audit #10 reached one determinant-cancellation proof error; the repair changes
only the two Cramer equation proof bodies. This batch adds 131 further L2
candidates in 18 separately scoped groups, including finite-dimensional
adjoints and weighted least squares, graph flux conservation, real enclosures,
finite posterior and Poisson variance, Gaussian normalization, calibration,
cyclic DFT, diffusion stability and reduced physical models. The inventory now
contains 516 statements (457 L2 and 59 existing L3), 103 independent benchmark
fixtures and thirteen gate self-tests. Pending circles explicitly distinguish
new scopes from historical successful evidence. All 197 newly introduced
statements since audit #9 require the next successful kernel/axiom audit.

The development priority is **L2 first** across all applicable scientific
and mathematical scopes; no additional L3 work is introduced in this batch.
See the [full L2 completion roadmap](docs/l2-completion.md) for the remaining
broad tasks. The restricted analytical models are not whole-method or
continuum-PDE certification, and engineering tasks need their own evidence.

See `docs/roadmap.md` for the campaign sequence and `docs/research/` for
scientific provenance. The source files use independent definitions and proofs
without embedded literature citations.
