# Initial research and verification roadmap

## Scope decisions

- Field geophysics first; laboratory characterization deferred.
- Reusable physical quantities and calibration abstractions within AxiomGeo.
  Extract into a shared Axiom dependency only after interfaces stabilize.
- Non-identifiable cases are required, not failures to hide.
- Lean specifications and checked proof evidence precede Rust; Python is the
  final public computational interface. Integrate AxiomAD, AxiomInfer and
  AxiomGP against their verified capabilities, not assumed future APIs.
- Keep research sources and attribution separate from implementation files.

## Campaign 001: initial foundations

| Module | Proof candidate | Remaining work |
|---|---|---|
| Quantity | Dimension algebra, linear conversion, semantic kind distinction | Affine/log units, rational dimensions, dimensional calculus, richer kinds |
| Calibration | Invertibility of known affine response | Uncertain calibration, saturation, transfer functions and timing |
| Inverse | Equivalent observations preclude global exact recovery | Likelihoods, partial identification, stability and resolution |
| Gravity | Sphere mass ambiguity for complete exterior profiles | Derivation from potential theory, typed field geometry |
| DC | Four ideal point-electrode formula reduces to Wenner and exact algebraic inverse | PDE derivation, admissible survey geometry, layered/anisotropic models |
| GPR | Ideal normal-incidence time and depth/time-zero tradeoff | Finite antenna geometry, layered Maxwell model, deconvolution |
| Radiometrics | Constant-rate exponential decay and ideal count means | ODE uniqueness, Poisson law, decay chains, spectral response |
| Seismic | Head-wave intercept algebra | Snell-law derivation, critical offset, first arrival and layered cases |
| Magnetics | Single axial point-dipole ambiguity | Vector fields, dipole derivation, arbitrary orientations |

## Next campaigns

1. Typed quantities, absolute/difference units, frames, tensors, positions,
   admissible survey/source/receiver geometries and observation operators.
2. Calibration identifiability, noise/covariance models, Gaussian and Poisson
   likelihoods; linear inverse theory and partial identification.
3. Potential theory, conservation laws and analytical forward derivations.
4. Layered DC, seismic, GPR, FDEM and TEM; radiometric spectra and NMR.
5. Signal processing, deconvolution, numerical integration and special functions.
6. Discrete differential operators, meshes, PDE methods, adjoints, and error bounds.
7. Bayesian spatial inversion, calibration-aware joint inference and survey design.
8. Native Rust kernels, correspondence and floating-point verification, then
   Python API and interactive scientific plotting.

Use per-theorem evidence. L0 = specification; L1 = checked mathematical
properties; L2 = applicable algorithm correctness; L3 = verified reference
algorithm and applicable numerical guarantees; L4 = native correspondence
and applicable floating-point error guarantees. Do not equate passing an axiom
audit with completion of all proof obligations in a module.

## Campaign 002: conditional analytical L2

The first audit (run 49209510081, commit
`db10c417c807263bc9d6bae2020eb6cddf46b80a`) succeeded for 40 theorems
with no disallowed axiom dependencies and nine scalar cases. The dependency
manifest from that run is committed to make the next run reproducible.

This campaign addresses the currently implemented idealized analytical core.
It does not certify methods that do not yet exist. L2 here means algebraic
algorithm correctness conditional on explicitly specified model laws. A
proof of a solver using a field formula does not prove that the formula is
a solution of a continuum boundary value problem. The latter remains a
separate physics obligation; the evidence receipt must not hide that gap.

| Group | L2 analytical targets | Outstanding physical/general obligations |
|---|---|---|
| Quantities | Round trips, composition, offsets, dimension checks | Point/difference type separation, general dimensioned calculus |
| Calibration | Two distinct standards, exact correction, noise propagation | Nonlinear and uncertain instruments |
| Inverse | Feature recovery, ambiguity witnesses, compatibility sets | Likelihoods, general inversion and posterior methods |
| DC | Four-source superposition, reciprocity, signed geometry inverse | Realizable arbitrary electrode geometries, half-space PDE derivation |
| Gravity | Exterior sphere formula, known-depth mass recovery, known-radius density recovery | Potential integral derivation, general density models and depth inversion |
| GPR | Known-speed/time-zero inverse, shared timing cancellation, ambiguity | Electromagnetic derivation, arbitrary offsets, antenna coupling |
| Magnetics | Axial moment inversion and equivalence | Full vector field and dipole derivation |
| Seismic | Positive critical factor, ideal head-wave branch inversion and crossover | Snell-law ray construction, head-wave admissibility, actual first arrivals |
| Radiometrics | Constant-rate decay, half-life, rate and expected count recovery | Decay ODE solution theorem, Poisson law and transport |

Important conventions: DC `geometricFactor` is the signed sum of reciprocal
lengths (the geometric coefficient), not the conventional multiplicative
apparent-resistivity factor. Positive distances alone do not guarantee a
realizable four-electrode survey. DC inverses require nonzero geometric
coefficient; physically admissible resistivity is positive. Gravity uses
signed excess mass and exterior points, with known centre depth in the L2
recovery. Seismic crossover compares ideal linear branches and is not a
standalone first-arrival solver. Radiometric count-mean inversion is not a
claim of exact recovery from a noisy count realization. Real-valued formulas
may be total in Lean, but their physical interpretation is restricted to their
stated domains and algorithmic inverse conditions.

The manifest `verification/campaign-l2.json` partitions all 131 audited
statements into nine groups and records the scope and outstanding work. A
successful consolidated CI receipt records checked analytical scope, not full
physics or native correspondence. The 21 scalar cases are independent
regression fixtures, not a substitute for kernel verification. No Rust or
Python public engine is introduced in this campaign.

## Campaigns 003-005: extended L2; exact-reference L3 pilot

Run 49211153123 on `ed7b85e98644a48cac78a3a9ee8715b362d02c4b`
passed the build, scalar fixtures, 131 theorem axiom records, and all nine
conditional analytical L2 groups. This is historical evidence for that commit,
not verification of the new files. The current patch adds 85 L2 statements
and 35 exact-reference L3 statements; all 120 await a kernel build.

| Group | Scope addressed | Remaining obligations |
|---|---|---|
| Geometry | Separate frame-tagged points/vectors, dot and distance, tensor adjoint, rigid translation/quarter turn, frame composition | General rotations, CRS, full typed tensor/differential calculus |
| Survey | Irregular indexed layouts, separated electrodes, ideal DC invariance and reciprocity, differential readouts | Topographic/borehole geometry, arbitrary physical observation operators |
| Affine quantities | Absolute points versus increments, unit round trips | Rational exponents and dimensional calculus |
| Noise | Gaussian mean objective and scaling, covariance algebra, Poisson mass recurrence and pooled rate objective | Probability normalization, moments, full covariance and stochastic calibration |
| Calibration bounds | Error identity and deterministic error envelope with uncertain gain/bias | Hierarchical uncertainty and nonlinear instrument response |
| Linear inverse | Scalar weighted ridge, normal equation, exact loss gap, two-variable positive-definite quadratic minimizer and uniqueness, Gaussian kernel shape | General sparse linear systems and normalized posterior, constrained optimization |
| Linear identifiability | Null-space equivalence and recoverable linear measurement features | Numerical rank, singular values, approximate resolution |
| Exact reference | Executable rational checked scalar linear solve, affine correction, list ridge and exact regression fixtures | General rational/real model correspondence, binary floating point and native execution |
| Bisection | Executable rational sign bracket, exact contraction and midpoint bound conditional on an existing rational root and strict monotonicity | Root existence for real functions, interval evaluation, native arithmetic |

The L3 pilot does not promote the full method inventory or all previously
verified analytical groups. Its narrow targets are exact rational algorithms:
`solveLinear` rejects zero coefficients; `ridge` rejects negative weights,
negative penalties and nonpositive curvature; `Bisection.solve` rejects reversed
or invalid sign brackets. The bisection guarantee is conditional on a strictly
increasing exact rational function and an existing rational root in the initial
bracket. It does not assert rational root existence from opposite signs. The
midpoint bound is initial interval width divided by 2^(n+1).

The L2 and L3 manifests jointly partition all 251 theorem statements. The L3
gate additionally requires the identified L2 campaign and its relevant groups.
An axiom receipt must be complete, without forbidden dependencies; each
benchmark case must have a passing receipt. The six gate self-tests use
synthetic receipts in a temporary directory to test rejection behavior only;
those receipts are not evidence that Lean proofs compiled. The 45 independent
scalar and rational fixtures are likewise not a substitute for kernel checking.

Next: resolve any CI proof failures, derive DC/gravity/magnetic kernels from
field theory, derive seismic ray geometry and layered reflection laws, verify
decay ODE and Poisson normalization, then extend to quadrature, discretizations,
linear solvers and interval error bounds. Do not equate exact-rational L3 with
floating-point L4 or continuum-physics completeness.


## Campaigns 008-011: reduced governing-equation derivations

The successful audit of patch 0007 (run 49259077913, commit
`f767743bb4ebefa135e9d902c55f4f71f5650554`) verified all 251 statements
and the two existing L2/L3 campaign receipts. All 45 benchmark cases and
six gate self-tests passed. The previous calibration elaboration timeout
was resolved without changing the theorem or permitted axioms.

New L2 obligations (not yet kernel-verified):

| Campaign | Group | Statements | Physical target |
|---|---|---:|---|
| 008 | Potential | 17 | Inverse-distance derivative, radial flux conservation, prescribed DC hemispherical flux, normal derivative at insulating plane, sphere interior Poisson radial reduction and exterior gradient |
| 009 | SeismicRays | 18 | Critical ray direction, Snell horizontal slowness, leg lengths and attained minimum, onset/crossover and original head-wave correspondence |
| 010 | EMWaves | 18 | Positive lossless speed and impedance, reduced plane-wave Faraday/Ampere derivatives, interface continuity, uniqueness and power, axial dipole potential gradient |
| 011 | DecayProbability | 15 | Decay IVP and integrating-factor uniqueness, population balance, attenuation, Poisson normalization and first raw moment |

Conventions and limits:

- Potential: radial outward field is minus the potential derivative; the
  gravity vertical anomaly uses positive depth separation and down-positive
  acceleration. Hemisphere area is assumed; the source normalization fixes
  the coefficient within the radial inverse-distance family, not uniqueness
  among arbitrary 3D fields. The uniform sphere interior potential has the
  radial Poisson source and matches the exterior value and derivative at
  positive radius. Full 3D distributional derivatives, arbitrary density
  integration, continuum boundary-value uniqueness and discretizations remain
  open.
- Seismic: positive upper and lower slownesses p > q, critical sine q/p,
  positive cosine, nonnegative depth and admissible horizontal legs. A
  projection inequality gives a global minimum for the specified broken
  path family when the critical path is admissible. It is not a general
  eikonal or all-wave first-arrival theorem. The previously implemented
  head-wave branch is now linked to the derived slowness factor.
- EM: transverse forward plane waves in homogeneous isotropic lossless media
  with positive permeability/permittivity; H = E/Z and B = mu H are distinct.
  The actual first derivatives satisfy the two reduced Maxwell equations.
  Interface coefficients are electric-field amplitudes, with the reflected
  magnetic-field sign reversed in the continuity equations. The power
  relation is for lossless normal incidence. Full vector Maxwell PDEs,
  backward-wave derivative proofs, dispersion, finite conductivity, arbitrary
  antennas and source derivation of the vector dipole remain open.
- Radioactivity: constant-rate decay is posed globally over differentiable
  real functions for uniqueness, with physical populations/rates/time
  restricted to nonnegative values. Cumulative removed population is not
  a random detected count. Narrow-beam attenuation omits scattering and
  build-up. Poisson normalization and first moment are over the entire
  infinite real series; nonnegativity requires a nonnegative mean. Formal
  probability measures, variance, independence, detector response and
  Gaussian normalization remain open.

The manifest now partitions 319 statements: 284 L2 and 35 existing L3.
The L3 prerequisites point to the expanded L2 campaign; the L3 theorem
statements and mathematical scopes are unchanged. Sixteen new independent
numerical cases bring the fixture count to 61. Finite-difference checks
use explicit tolerances; the Poisson numerical check is a truncated
recurrence only, distinct from the proposed infinite-series proof. None of
these numerical cases establishes kernel verification by itself.

Next: layered-earth and material-interface models (012), discrete signals
and convolution (013), certified quadrature (014), exact/reference linear
solvers and residual bounds (015). Subsequently build verified discrete
operators, stability and convergence results before native implementation.


## Living full-library verification map

The historical audit of campaigns 008-011 passed on 15 December 2026 in run
49469645888 (`633f6aba45601dad1cbb1c0862793b37efc3f942`): 319 audited statements,
284 L2 and 35 L3, 61 benchmark fixtures and eight gate self-tests. Earlier
pending language in this document records the state when those campaigns
were proposed.

The [progress inventory](progress/progress.md) decomposes the full planned
field-geophysics library into stable scoped work items. It supplements this
campaign history; it does not define proof obligations or replace the audit
manifests. Every successful audit generates an updated evidence-backed map.
See [refresh instructions](progress/UPDATE.md) for the procedure.

## Campaigns 012-015: layered physics and numerical reference extensions

Audit #9 ([run 49520451174](https://github.com/ahartikainen/AxiomGeo/actions/runs/49520451174),
commit `f4955c2fdf1d26f4cd675960a76bd9a7cca89d28`) passed the full 319-theorem
build and axiom gate (284 L2, 35 L3), all 61 independent fixtures, eight gate
self-tests, 14 progress self-tests and CI progress generation. Its audited
proof inputs equal audit #8's inputs. The committed progress snapshot records
this successful run, while the following new scopes are pending Lean CI.

| Campaign | Audit group | Level | New statements | Scope |
|---|---|---|---:|---|
| 012 | Layered | L2 | 15 | Uniform-current normal and uniform-field tangential two-slab resistivity, normal travel times and scaling ambiguity |
| 013 | Convolution | L2 | 14 | Rectangular zero-padded convolution, adjoint, null directions and zero-loss prior uniqueness |
| 013 | ConvolutionReference | L3 | 5 | Executable rational convolution, real correspondence and exact fixtures |
| 014 | MidpointBound | L2 | 6 | Actual real integral panel error given a midpoint-relative Lipschitz bound and interval integrability |
| 014 | QuadratureReference | L3 | 9 | Checked rational panel values/radius and real integral correspondence under certified sample assumptions |
| 015 | Linear2 | L2 | 7 | Nonsingular two-by-two solve equations, uniqueness and real residual bounds |
| 015 | Linear2Reference | L3 | 10 | Exact rational two-by-two solve, singular rejection and real residual certificates |

Scope conventions:

- Slabs: all directional inequalities require positive layer thicknesses and
  resistivities; normal and tangential fields have different averaging rules.
  The area-specific resistance R*A is sum(h_i*rho_i); sheet
  conductance is sum(h_i/rho_i). This is not the layered surface-electrode
  apparent-resistivity forward map. The two-layer normal-time inversion
  assumes known total thickness and distinct known slownesses. Scaling both
  thicknesses and inversely scaling slownesses demonstrates non-identifiability.
- Signals: a signed-lag finite kernel maps an input window to an arbitrary
  output window with the same zero index origin. Values beyond the input
  are zero; convolution is not cyclic. Its adjoint swaps the input and
  output domains and reflects the kernel. A nonzero null direction gives
  observational equivalence. A positive-penalty zero-loss prior is unique,
  but no general Tikhonov, sparse or blind deconvolution solver is certified.
- Quadrature: one ordered interval, an integrable real function, an exact
  rational midpoint sample matching the real function, and a certified
  nonnegative Lipschitz bound relative to that midpoint. The conservative
  radius L*(b-a)^2/2 follows from the actual interval integral; it is not a
  numerical convergence heuristic. Zero width is supported. A wrong sample
  or unproved Lipschitz bound invalidates the certificate. Composite/adaptive
  quadrature, certified evaluation of transcendental functions and tighter
  error bounds remain separate tasks.
- Linear solve: exact 2x2 nonsingular systems, including zero leading pivot
  and negative determinant. Singular matrices are rejected, not assigned a
  pseudoinverse. Residual bounds divide by the absolute determinant; poor
  conditioning can amplify small residuals. General matrices, pivoted
  factorization correctness, sparse solvers and native floating point remain
  open. No Rust correspondence or L4 claims are introduced.

The manifests now partition 385 statements (326 L2, 59 L3), of which 66
are new candidates. Twenty independent cases bring the fixture count to 81;
three additional gate tests exercise new-group omission, failed fixtures and
invalid L3 prerequisites. The roadmap adds seven explicitly scoped circles
without replacing the broader still-planned items. The last successful
snapshot remains 319 statements until a successful matching audit advances it.

Next: composite certified integration and general exact linear algebra,
then discrete gradient/divergence and conservation (016), consistency,
stability and convergence (017), and adjoint sensitivities (018).


## Campaign 016: L2-first breadth foundations

Run 49525436258 (#10, `49281847e1019ed4a09cb6c63942e087094326fa`)
failed at `L2/Linear2.lean` during the second Cramer equation. All 81
benchmark checks, eleven gate tests and fourteen progress tests passed.
The two equation proofs now explicitly combine numerators over the shared
nonzero determinant; no statement is weakened. The last audited evidence
remains #9, 319 statements.

New L2-only scope groups (all awaiting Lean CI):

| Group | Statements | Scoped correctness target |
|---|---:|---|
| FiniteOperators | 8 | Arbitrary finite real rectangular linear operator transpose, Euclidean pairing, positive-semidefinite normal operator and null-space equivalence |
| FiniteQuadratic | 6 | Arbitrary finite real weighted least-squares objective, nonnegative weights including masked rows, positive isotropic ridge, exact gap and conditional normal-equation optimality and uniqueness |
| ConservativeGraph | 8 | Finite oriented graph with head-positive incidence adjoint, zero net divergence, weighted graph Laplacian energy and edgewise equality for zero energy at positive weights |
| FiniteProbability | 11 | Real finite-state normalized posterior given nonzero evidence, positive evidence witness, support and likelihood scaling, bounded expectation, infinite Poisson second factorial/raw moment and central second moment |
| IntervalEnclosures | 6 | Real balls with nonnegative radii, addition, negation, multiplication enclosure and exclusion of zero |
| LayeredFlux | 7 | Arbitrary finite set of constant positive thickness and conductivity series layers of equal area, prescribed drop and unique common flux, nonnegative dissipation, resistance equivalence; conditional thermal/hydraulic/electrical interpretation |
| GPROffset | 7 | Homogeneous point-reflector two-way travel-time hyperbola, squared moveout, nonnegative depth and positive slowness identifiable at two distinct squared offsets |
| DetectorResponse | 8 | Ideal nonparalyzable rate model, physical domain and saturation, exact inverse/injectivity and correction error amplification |
| Relaxation | 6 | Constant equilibrium longitudinal relaxation ODE, global differentiable solution uniqueness, semigroup and ideal inversion recovery null |
| AcousticInterface | 5 | Positive scalar acoustic impedances, pressure/particle velocity continuity, unique amplitudes, lossless power conservation |
| Petrophysics | 7 | Assumed Archie exponents two with positive parameters, porosity-saturation ambiguity, product recovery, convex two-endmember linear mixture and fraction recovery |
| DebyeResponse | 9 | Algebraic in-phase and quadrature for 1/(1+i omega tau), inversion, positive real and passive modulus, product recovery and frequency-time tradeoff |
| TimeStepping | 9 | Exact real three-point explicit diffusion stencil, CFL-dependent maximum principle and max norm stability, unique implicit scalar decay update and contraction, explicit decay positivity |
| GaussianDensity | 6 | Positive exponent coefficient, exact integral normalization via Mathlib, integrability, symmetry and density ratio |
| CalibrationModels | 8 | Strict monotonicity and injectivity of nonnegative-input quadratic response with positive gain and nonnegative curvature, clipping non-injectivity, affine time-difference correction |
| SignalStability | 8 | Normalized finite nonnegative weighted average, monotonicity and max-norm perturbation bound, affine two-point interpolation and weighted background subtraction projection |
| CyclicDFT | 6 | Mathlib exact finite cyclic complex DFT, inverse roundtrip, DC component, linearity, injectivity, and double transform identity |
| VectorPotential | 6 | Three actual coordinate derivatives of the inverse-distance point potential away from the origin; algebraic vector dipole component axial/equatorial limits and source linearity |

The batch adds 131 L2 statements, 22 independent fixtures (including
explicit out-of-domain and non-identifiability cases) and two gate rejection
tests. There are 516 declared statements (457 L2 and 59 existing L3).
No new L3 work or new axioms are introduced. DFT inversion and Gaussian
normalization reuse pinned Mathlib results. Scope boundaries remain explicit
in the manifest and are not silently expanded to broader methods.

The [L2 completion roadmap](l2-completion.md) records all remaining planned
library items, scientific contracts, and separate delivery/validation work.
The README map remains historical/pending until the next successful audit.


## Campaign 017: observations, constraints and conservative transport (L2)

Audit #11 failed only in the interval-enclosure, conservative-graph and
nonparalyzable detector-response modules. The previous 2x2 determinant fix
compiled, as did 15 of the 18 L2 foundation modules. The next patch repairs
parser spacing, expands both gradient occurrences in the graph energy proof,
and cancels detector denominators using individually proved equalities.
No existing theorem statements are weakened. The full audit is still required.

The new L2 scopes are recorded in `verification/campaign-l2.json`: general
finite observation composition and masks, factor-covariance propagation,
separable box-constrained least squares, composite midpoint error bounds,
fixed-ray slowness tomography, homogeneous MT impedance in the reduced
quasi-static model, planar slab gravity, backward transverse lossless Maxwell
waves, two-cell conservative exchange, and a parent/daughter constant-rate
population ODE for distinct rates. These do not assert completion of general
inverse problems, PDE solutions or instrument models. Fifteen independent
fixtures check nonidentifiability, zero-width quadrature panels, active box
bounds, covariance null directions, both decay-rate orders, and the failure
of positivity for an oversized exchange step. No new L3 targets are added.
The existing L3 prerequisites point to the expanded L2 campaign.

Next L2 priority: general constitutive tensors and differential operators,
variational and finite-volume discretizations, positive and constrained
inverse systems, layered DC/IP/EM kernels, and method-specific uniqueness or
nonidentifiability. Preserve all broad catalogue tasks and promote only on
matching kernel and axiom evidence.


## Offline campaign 018: independent L2 contracts

The user-directed development phase accumulates local patches without
launching Actions. Audit #12's three reported failures are addressed without
changing the intended theorem claims. Add 155 candidates across 19 scoped
L2 groups, with 19 independent fixtures. Preserve all prior theorem names,
L3 group definitions and the historical audit snapshot. The mathematical
contracts include general orthogonal frames, rational dimensions, clock
transfer, robust losses, variational inverse objectives, capacity-balanced
mixing, layered DC spectral transfer, elastic energy, finite ray and count
models, Markov prediction, graph boundary-value uniqueness and anisotropic
constitutive tensors. All require kernel verification. The broad parents
remain visible. See `l2-offline-campaign.md` for detailed mappings and limits.


## Offline campaign 019: continuum, inverse and observation contracts

Continue from local batch 018 without an Actions dispatch. Add 138 L2
candidates in 18 groups and 20 independent fixtures. The 819 L2 and 59
existing L3 statements are a candidate inventory; retain the historical
319-theorem verified snapshot. The new contracts include actual real
coordinate derivatives of polynomial potentials, variable-coefficient 1D
constant-flux uniqueness, exact integrated P1 element stiffness, general
finite-dimensional residual and regularization bounds, nonlinear objective
remainder certificates, exact reciprocal enclosures, conditional moments,
complex density, layered passive reflection, conducting dispersion, radial
Darcy flow, equal-rate decay, diagonal inverse filtering, matched templates,
directional objective derivatives, trajectory segments and dipole geometry.
The manifest and ledger record the precise assumptions and remaining parent
obligations. No L3 extension or new verification promotion.


## Offline campaign 020: method-specific and numerical contracts

Continue the cumulative local branch with no GitHub push or CI dispatch.
Add 147 scoped L2 candidates in 18 groups, with 21 independent fixtures.
Retain all 878 earlier theorem names, 59 L3 obligations, and historical
319-theorem evidence. The new group scopes explicitly distinguish reduced
physical equations from unrestricted continuum PDEs, exact discrete
operators from mesh-to-PDE convergence, and scalar/separable or supplied
search-direction optimization from full coupled solver correctness. The
complete inventory, parent mappings, and remaining obligations are in
`l2-offline-campaign.md`. No proof-level promotion.
