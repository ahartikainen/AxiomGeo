# Offline L2 candidate campaign

Status: **in progress; not ready for consolidated verification**.

Apply patches in numerical order, on a local branch based on the patch 0017 source tree. No GitHub push, no Actions dispatch, and no new proof-level promotion during this phase. The committed historical snapshot stays unchanged. `k` continues with another independent batch. Candidate completion is distinct from kernel verification.

| Batch | New L2 statements | L2 inventory | L3 inventory | Status |
|---|---:|---:|---:|---|
| Through 017 | — | 526 | 59 | Audit #12 failed; historical 319 audited |
| 018 | 155 | 681 | 59 | Written, awaiting elaboration/kernel check |

## Batch 018: proof groups and broad parent tasks

These groups are child obligations; none automatically completes the broader parent task. All 173 broad parent/engineering tasks remain in the catalogue.

| Group | Theorems | Related parent task IDs |
|---|---:|---|
| `RationalDimensions` | 9 | foundations.rational-units; foundations.dim-calculus |
| `OrthogonalFrames` | 7 | foundations.crs; foundations.terrain |
| `ClockNetworks` | 8 | foundations.time; calibration.timing; calibration.drift |
| `CensoredRobust` | 13 | probability.robust; inverse.regularize |
| `VariationalInverse` | 10 | inverse.constraints; inverse.opt; inverse.nonlinear |
| `FiniteMixing` | 8 | numerical.fv; numerical.ode; numerical.pde; other.tracer; other.thermal |
| `LayeredDCTransfer` | 11 | electrical.dc-layers; fields.layered |
| `SpectralIPMixture` | 7 | electrical.ip-spec; fields.em-mix |
| `ElasticEnergy` | 9 | fields.elastic; fields.moduli; other.geotech |
| `Demagnetization` | 8 | magnetics.induced; magnetics.invert |
| `MultilayerRays` | 6 | seismic.multi; seismic.tomography |
| `SpectralCounts` | 9 | radiometry.spectra; radiometry.spectral-inverse; radiometry.detector |
| `StableFilter` | 8 | signals.filter; signals.deconv |
| `SpatialPrediction` | 10 | bayes.gp; bayes.uq; bayes.posterior |
| `JointResolution` | 6 | inverse.joint-inverse; inverse.rank; inverse.partial |
| `GraphDirichlet` | 5 | numerical.diff; numerical.fv; numerical.fem; fields.pde; electrical.ert2; electrical.ert3 |
| `AnisotropicFlux` | 5 | fields.anisotropy; electrical.dc-anis; other.hydro |
| `FiniteStateFilter` | 8 | bayes.filter; bayes.infer; probability.uncertain |
| `PathAttenuation` | 8 | radiometry.transport; radiometry.muon; radiometry.airborne |

## Exact contracts and exclusions

### RationalDimensions (9)

Candidate scope: Rational exponent vectors over arbitrary base dimensions, multiplicative power identities and dimension identities for products, chain rule and integral/derivative cancellation.

Still open: Actual real powers and logarithmic units, typed differentiation/integration operators, domain restrictions and dimensional function semantics.

### OrthogonalFrames (7)

Candidate scope: Arbitrary finite orthogonal real coordinate transformations with certified transpose inverses; preserve inner products, squared distances, translations and round trips.

Still open: Construction of rotations, determinant orientation, geodetic projections, nonlinear coordinate changes and uncertain geometry.

### ClockNetworks (8)

Candidate scope: Exact transfer between independently offset constant-rate clocks, round trips, composition, common-origin ambiguity and error bound under positive gain.

Still open: Time-varying clocks, stochastic clock uncertainty, synchronization protocols, latency estimation and timestamp discretization.

### CensoredRobust (13)

Candidate scope: Interval residual zero set, endpoint behavior, translation invariance and Lipschitz bound, Huber objective symmetry, strict minimum for positive threshold and quadratic envelope.

Still open: Normalized robust/censored likelihoods, missingness mechanisms, vector Huber optimization, subgradient and differentiability at boundaries.

### VariationalInverse (10)

Candidate scope: Sufficiency of variational inequality for arbitrary specified feasible set, loss-gap/ridge bound and uniqueness, directional scaling and exact positive-curvature line minimization.

Still open: Necessity for convex feasible sets, existence, KKT multipliers, nonlinear objectives, general trust region and iterative optimization convergence.

### FiniteMixing (8)

Candidate scope: Finite row-stochastic real update, order and maximum principle, capacity-weighted column conservation, sup error nonexpansion and finite-step invariance.

Still open: Constructing admissible updates from general physical meshes, CFL analysis for nonconstant steps, consistency, multidimensional PDE convergence.

### LayeredDCTransfer (11)

Candidate scope: Positive scalar spectral impedance transfer for t in [0,1], zero/thick/homogeneous limits, bounds, monotonicity in load and finite layer-stack positivity/homogeneous reduction.

Still open: Derivation of t=tanh(kh) from potential/flux matching, Hankel integration, surface electrode Green functions, layer inversion and arbitrary geometries.

### SpectralIPMixture (7)

Candidate scope: Finite Debye mixture real and imaginary response, DC value, passive signs, weight superposition and frequency-time ambiguity.

Still open: Continuous relaxation spectra, general Cole-Cole complex powers, time-domain IP, dispersion PDE and inversion.

### ElasticEnergy (9)

Candidate scope: Full six-component symmetric strain tensor, deviatoric trace, bulk/shear energy, positivity, stress work and reciprocity, hydrostatic and pure-shear limits.

Still open: General anisotropic elasticity, tensor calculus, continuum balance, elastic wave PDE, Gassmann and nonlinear mechanics.

### Demagnetization (8)

Candidate scope: Scalar principal-axis uniformly magnetized ellipsoid constitutive solution and uniqueness, positivity, demagnetization bound, susceptibility recovery and remanence ambiguity.

Still open: Derivation of ellipsoid demagnetizing factors, vector anisotropic susceptibility, interacting bodies, hysteresis, spatial inversion.

### MultilayerRays (6)

Candidate scope: Finite leg family with shared horizontal slowness, lower bound and attained global minimum over the specified broken paths, physical admissibility and offset slope.

Still open: All ray branches, general eikonal fields, dipping/anisotropic layers, full wave modes, travel time selection and multilayer inversion.

### SpectralCounts (9)

Candidate scope: Finite nonnegative channel response, exposure/background, total expected signal and efficiency conservation, nullspace ambiguity, exact injective unmixing and efficiency-activity tradeoff.

Still open: Stochastic count law with dead-time/pile-up, detector transport, energy calibration, continuum spectra, inference under noise and spatial survey inversion.

### StableFilter (8)

Candidate scope: Exact scalar causal recurrence, fixed point, finite-step initial error, input/initial perturbation bound and invariant error envelope.

Still open: General IIR/FIR transfer, frequency domain, high-order state-space realization, deconvolution and floating-point stability.

### SpatialPrediction (10)

Candidate scope: Finite feature covariance symmetry, unbiased constant prediction, explicit prediction-error variance, noise floor and scalar Schur-complement optimum/nonnegativity.

Still open: Measure-level GP conditioning, general matrix kriging, covariance kernels and hyperparameter inference, AxiomGP correspondence.

### JointResolution (6)

Candidate scope: Pair of independent finite linear observation modalities, joint equivalence iff common kernel, exact common-nullspace nonidentifiability and injectivity conditions, identifiable linear features.

Still open: Nonlinear and empirical coupling, resolution under noise, survey design, quantitative stability, time-varying calibration.

### GraphDirichlet (5)

Candidate scope: Undirected graph connectivity, linear graph Laplacian difference, positive edge-weight boundary-value uniqueness on components meeting the Dirichlet set and constant null solutions on components.

Still open: Existence, mesh-to-continuum consistency, coercivity estimates, nonzero Neumann boundaries, general PDE discretization and sparse solvers.

### AnisotropicFlux (5)

Candidate scope: Symmetric finite constitutive tensor from orthogonal principal axes, reciprocity, positive energy and definiteness, isotropic limit.

Still open: General anisotropic tensor field calculus, spatial variation, interfaces, nonlinear material laws, full PDE solutions and inversion.

### FiniteStateFilter (8)

Candidate scope: Arbitrary finite previous/next state spaces, stochastic transition prediction preserves mass and nonnegativity, positive-evidence posterior normalization/support, uninformative updates and rank-one transition ambiguity.

Still open: Measure-level HMMs, smoothing, SMC/HMC, likelihood derivation, convergence and AxiomInfer interface correspondence.

### PathAttenuation (8)

Candidate scope: Finite cell column mass under constant effective attenuation coefficient, nonnegative/passive transmission, monotone density dependence, superposition and exact log recovery, equivalence iff same column mass.

Still open: Actual muon energy-loss and transport, scattering/build-up, energy-dependent cross-sections, detector response and density tomography.

## Remaining work

The next batches should prioritize the full continuum/differential and discretization contracts, normalized observation distributions, nonlinear and coupled constrained inversion, general layered electromagnetic forward models, and method-specific inverse problems and Axiom-family mathematical interface contracts. Use the complete broad task list in `l2-completion.md`; retain explicit mathematical blockers rather than assume a broad task is finished. No new L3/L4 claims.

Readiness to run a consolidated audit requires a reviewed inventory of applicable scope obligations, complete proof candidates for those obligations (or explicitly documented unresolved blockers), independent cases and intact audit gates. Successful certification additionally requires a matching kernel/axiom receipt and all relevant tests.
