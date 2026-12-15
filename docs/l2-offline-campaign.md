# Offline L2 candidate campaign

Status: **in progress; not ready for consolidated verification**.

Apply patches in numerical order, on a local branch based on the patch 0017 source tree. No GitHub push, no Actions dispatch, and no new proof-level promotion during this phase. The committed historical snapshot stays unchanged. `k` continues with another independent batch. Candidate completion is distinct from kernel verification.

| Batch | New L2 statements | L2 inventory | L3 inventory | Status |
|---|---:|---:|---:|---|
| Through 017 | — | 526 | 59 | Audit #12 failed; historical 319 audited |
| 018 | 155 | 681 | 59 | Written, awaiting elaboration/kernel check |
| 019 | 138 | 819 | 59 | Written, awaiting elaboration/kernel check |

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

## Batch 019: continuum, inverse and observation contracts

18 scoped child groups with 138 L2 proof candidates. 20 independent fixtures cover every new group; no Lean invocation or CI run was performed. Historical evidence and all 173 broad catalogue items are retained. The group-to-parent mapping follows.

| Group | Theorems | Related parent task IDs |
|---|---:|---|
| `ContinuumFlux` | 9 | fields.pde; fields.conserve; electrical.dc-anis; other.thermal; other.hydro |
| `PolynomialField` | 8 | fields.vector; fields.pde; fields.green; gravity.gradient; numerical.diff |
| `LinearElements` | 8 | numerical.fem; numerical.grid; numerical.diff; fields.pde; electrical.ert2 |
| `FiniteResidualBounds` | 7 | numerical.linear; numerical.residual; numerical.krylov; inverse.partial; inverse.rank |
| `GeneralRegularization` | 9 | inverse.regularize; inverse.rank; inverse.constraints; inverse.joint-inverse; numerical.linear |
| `NonlinearModelBounds` | 5 | inverse.nonlinear; inverse.opt; inverse.initial; bayes.surrogate; bayes.ad |
| `ReciprocalEnclosures` | 6 | numerical.interval; numerical.errors; numerical.special |
| `ConditionalMoments` | 9 | probability.cov; probability.uncertain; probability.diagnostics; bayes.uq; bayes.hier; bayes.posterior |
| `ComplexLikelihood` | 8 | probability.complex; probability.gauss; em.lossy; electrical.ip-spec |
| `LayerReflection` | 10 | fields.layered; em.gpr-offset; em.em3; seismic.reflection; em.gpr-image |
| `ConductingDispersion` | 10 | em.lossy; em.maxwell; em.mt; em.fdem; em.tem; fields.em-mix |
| `RadialDarcy` | 7 | other.hydro; other.tracer; fields.conserve; inverse.partial |
| `EqualRateDecay` | 6 | radiometry.chains; radiometry.transport |
| `SpectralInverse` | 9 | signals.deconv; signals.svd; signals.filter; inverse.regularize; inverse.rank |
| `MatchedTemplates` | 7 | signals.corr; signals.picking; inverse.fingerprints; seismic.pick; em.gpr-antenna |
| `DirectionalCalculus` | 6 | bayes.ad; numerical.adjoint; inverse.nonlinear; inverse.design; foundations.dim-calculus |
| `BoreholeSegments` | 7 | foundations.terrain; foundations.crs; seismic.borehole; other.borehole |
| `DipoleCoupling` | 7 | magnetics.vector; magnetics.correct; em.fdem-geometry; em.fdem; magnetics.invert |

## Batch 019 exact contracts and exclusions

### ContinuumFlux (9)

Candidate scope: Actual real derivative and conserved flux for a supplied differentiable resistance primitive with derivative 1/k; two-boundary construction and uniqueness among differentiable constant-flux solutions with nonzero resistance difference.

Still open: Existence of a resistance primitive for arbitrary coefficients, weak interfaces and discontinuities, multidimensional elliptic PDEs, source distributions and boundary conditions beyond the stated one-dimensional problem.

### PolynomialField (8)

Candidate scope: Actual coordinate derivatives and second coordinate derivatives for an arbitrary real Cartesian quadratic potential including mixed terms; constant Laplacian, harmonic iff condition and mixed xy derivative equality.

Still open: General smooth vector/tensor fields, curl identities in generality, integral identities, arbitrary boundary solutions, distributions and non-polynomial fundamental solutions.

### LinearElements (8)

Candidate scope: P1 affine shape functions, nodal values and affine reproduction, actual element derivative and real interval-integrated constant-coefficient stiffness, symmetry, nonnegative energy and constant nullspace.

Still open: General element mappings, multidimensional or higher-order finite elements, assembly existence, boundary loads, variational convergence and mesh-to-continuum error.

### FiniteResidualBounds (7)

Candidate scope: Finite Euclidean inner-product Cauchy-Schwarz, squared norm zero iff zero, injectivity under supplied positive quadratic-form lower bound, exact residual action and squared a posteriori error bound for an existing solution.

Still open: Existence and constructive solve, computation of coercivity or singular values, indefinite/rank-deficient conditioning, Krylov iteration and floating-point errors.

### GeneralRegularization (9)

Candidate scope: Arbitrary finite rectangular data and regularizer matrices with nonnegative row weights; exact quadratic expansion, stationary optimum, common-kernel energy zero iff for positive weights and uniqueness under trivial common kernel.

Still open: Existence, nonsmooth TV and sparsity, inequality feasibility and KKT conditions, nonlinear coupling, automatic regularization selection and solver convergence.

### NonlinearModelBounds (5)

Candidate scope: Finite weighted squared objective mismatch bound from supplied channelwise absolute remainder radii, guaranteed decrease, actual reduction bound and lower bound on positive predicted-reduction acceptance ratio.

Still open: Deriving remainders for arbitrary forward maps, actual Gauss-Newton or LM step construction, trust-region update/convergence, nonsmooth and constrained nonlinear problems.

### ReciprocalEnclosures (6)

Candidate scope: Exact-real centre-radius separation from zero, reciprocal difference identity, sound reciprocal radius and product-based division for a denominator ball with positive separation.

Still open: Validated input rejection wrapper, outward rounded machine arithmetic, transcendental enclosures and native interval implementation; no soundness claim when the denominator ball includes zero.

### ConditionalMoments (9)

Candidate scope: Finite normalized conditional laws, mean and centered variance properties, squared-loss decomposition, joint normalization, law of total expectation and law of total variance under the stated normalization.

Still open: Measure-theoretic conditional expectation, continuous mixtures and full covariance tensor, hierarchical inference algorithms, stochastic calibration and empirical coverage.

### ComplexLikelihood (8)

Candidate scope: Equal-precision independent real and imaginary residual density, rotation-invariant squared residual and density, positivity, conditional and iterated real Lebesgue integral normalization.

Still open: Fubini/product-measure correspondence as a separate formal result, noncircular and correlated complex Gaussian laws, complex covariance and uncertain instrument phase.

### LayerReflection (10)

Candidate scope: Positive-impedance real interface reflection, reverse sign and matched limit, passive real fractional-linear recursion with supplied nonnegative return factor at most one, finite stack bounded in magnitude below one.

Still open: Complex phase and lossy transfer matrices, derivation of the propagation factor and recursion from full field matching, oblique incidence and mode conversion, general waveforms and inverse layered solver.

### ConductingDispersion (10)

Candidate scope: Nonnegative real and imaginary parts of the square-root dispersion branch for A+iB with B nonnegative; exact real and imaginary relations, phase at least attenuation for A nonnegative, lossless limit and passive exponential decay.

Still open: Derivation of the dispersion relation from conductive Maxwell PDEs, complex field differentiation, dispersion across frequency and layers, full source and boundary problems.

### RadialDarcy (7)

Candidate scope: Logarithmic head in a homogeneous confined aquifer, actual derivative away from zero radius, conservation of signed radial discharge, monotonicity on positive radii, transmissivity recovery and flow/transmissivity scale ambiguity.

Still open: Transient well response, heterogeneous or unsaturated flow, source distribution, finite well geometry, groundwater transport PDEs and realistic uncertainty.

### EqualRateDecay (6)

Candidate scope: Analytic equal-rate daughter population, initial value, actual product-rule differential equation, nonnegative populations on physical domains, derivative of total population and degenerate zero-rate/parent limits.

Still open: General branching decay networks, uniqueness of the coupled equal-rate system as a whole, long-chain equilibrium, stochastic decay counts and detector transport.

### SpectralInverse (9)

Candidate scope: Real diagonal spectral filter with positive ridge; normal equation, exact loss gap and unique scalar optimum, zero modes, exact unregularized inverse when nonzero, filter gain bound and resolution fraction; finite separable optimum.

Still open: Constructing an SVD or FFT basis, complex spectral adjoints and convolution correspondence, non-diagonal penalties, sparse/blind inverse, algorithm and finite-precision convergence.

### MatchedTemplates (7)

Candidate scope: Finite real template amplitude with nonzero squared norm, exact normal equation and loss gap, optimal amplitude, orthogonal residual, exact scaled-template recovery and Cauchy-Schwarz score bound.

Still open: Unknown shift/phase or template family search, noise distribution and detection thresholds, multiple templates, blind deconvolution and probabilistic picking.

### DirectionalCalculus (6)

Candidate scope: Actual HasDerivAt weighted residual derivative, finite sum derivative, linear observation-channel derivative and scalar composition chain rule; adjoint form of a transformed finite weighted squared objective along a differentiable parameter path.

Still open: Full Frechet differentiability in arbitrary spaces, implicit/state-equation sensitivities, dimensional calculus and implementation correspondence to AxiomAD, native JVP/VJP or AD tapes.

### BoreholeSegments (7)

Candidate scope: Arbitrary finite Cartesian affine segment, start/end/reversal, coordinate interval bounds, exact squared displacement, consistent subsegment interpolation and injective nondegenerate parameterization.

Still open: Measured-depth construction, curved and surveyed trajectories, orientation/deviation uncertainty, coordinate reference systems and logging tool response.

### DipoleCoupling (7)

Candidate scope: Ideal prescribed-axis point-dipole vector kernel, projected receiver coupling, reciprocity, axis reversal, axial and transverse limits, receiver null directions and inverse-cube scaling.

Still open: Derivation from magnetostatic PDE and source distributions, finite coils and complex conductive secondary field, gradient tensor, distributed magnetization and inverse surveys.

## Remaining work

Next: complete continuum first-order field operators and their differential identities, boundary conditions and source/Green-function correspondence; conservative spatial discretization, general convex optimality/optimization, normalized and correlated observation models, multilayer EM/DC boundary and transform derivations, advanced method-specific inverse problems and Axiom-family mathematical interface contracts. Use the complete broad task list in `l2-completion.md`; retain explicit mathematical blockers rather than assume a broad task is finished. No new L3/L4 claims.

Readiness to run a consolidated audit requires a reviewed inventory of applicable scope obligations, complete proof candidates for those obligations (or explicitly documented unresolved blockers), independent cases and intact audit gates. Successful certification additionally requires a matching kernel/axiom receipt and all relevant tests.
