# AxiomGeo full progress inventory

285 scoped work items · 22 audited groups · 319 statements in last successful audit

Last successful [audit 49520451174](https://github.com/ahartikainen/AxiomGeo/actions/runs/49520451174): `f4955c2fdf1d26f4cd675960a76bd9a7cca89d28`. 61 fixtures, 8 gate tests.

Proof inputs differ from the last successful audit; levels are historical scope evidence.

Each row is a scoped task, not a weighted fraction of the entire project. Planned means not yet audited; no L4 status is inferred from L2/L3 receipts.

| State | Items | Meaning |
|---|---:|---|
| planned | 173 | Planned |
| pending | 90 | Awaiting audit |
| L0 | 0 | L0 Specification |
| L1 | 0 | L1 Checked properties |
| L2 | 20 | L2 Scoped correctness |
| L3 | 2 | L3 Verified reference |
| L4 | 0 | L4 Native + error guarantees |

## Quantities, geometry & data

| Item | Status | Scope / remaining obligations |
|---|---|---|
| SI dimensions and linear/affine units (`foundations.units`) | L2 · 31 statements | dimension algebra, linear and affine conversions, semantic tags and dimension identities. **Outside this scope:** affine point/vector type separation, general dimensioned calculus and typed method execution. |
| Absolute quantities and increments (`foundations.points`) | L2 · 5 statements | Separate absolute coordinates and increments, reversible affine units and offset-free differences. **Outside this scope:** rational dimensions, logarithmic units and dimensioned differential operators. |
| Points, vectors, tensors and rigid frames (`foundations.geometry`) | L2 · 25 statements | Typed 3D points/vectors, dot products, Euclidean distance, tensor transpose and adjoint, inverse and composition of certified rigid frames; concrete checked z-axis quarter-turn. **Outside this scope:** general rotation construction, geodetic CRS, uncertainty in frames, dimensional tensor calculus. |
| Indexed surveys and electrode geometry (`foundations.survey`) | L2 · 8 statements | Independent indexed sources and receivers, realizable separated four-electrode geometry, ideal DC invariance and reciprocal layouts, difference channels. **Outside this scope:** topography and non-planar DC boundaries, nonzero geometric coefficients, borehole trajectories, arbitrary sensor response. |
| Rational powers and logarithmic units (`foundations.rational-units`) | planned | Planned work item; no audited scope yet. |
| Dimensioned differentiation, integration and Jacobians (`foundations.dim-calculus`) | planned | Planned work item; no audited scope yet. |
| Geodetic CRS, map projections and general rotations (`foundations.crs`) | planned | Planned work item; no audited scope yet. |
| Terrain, borehole trajectories and irregular geometry (`foundations.terrain`) | planned | Planned work item; no audited scope yet. |
| Typed observations, masks, covariance and provenance (`foundations.data`) | planned | Planned work item; no audited scope yet. |
| General source/receiver observation operators (`foundations.survey-ops`) | planned | Planned work item; no audited scope yet. |
| Time synchronization, coordinate and clock uncertainty (`foundations.time`) | planned | Planned work item; no audited scope yet. |
| Finite observation composition, masks and time-lapse (`foundations.observation-composition`) | pending · 6 statements | Finite linear observation composition with independent indices, mask idempotence and equivalence on retained channels, and common additive background cancellation before time-lapse transforms. **Outside this scope:** General nonlinear and time-varying observation operators, uncertainty in timestamps and geometry, actual sensor data contracts. |
| Rational dimensions and calculus dimension identities (`foundations.rational-dimension-algebra`) | pending · 9 statements | Rational exponent vectors over arbitrary base dimensions, multiplicative power identities and dimension identities for products, chain rule and integral/derivative cancellation. **Outside this scope:** Actual real powers and logarithmic units, typed differentiation/integration operators, domain restrictions and dimensional function semantics. |
| General orthogonal affine frames (`foundations.orthogonal-affine-frames`) | pending · 7 statements | Arbitrary finite orthogonal real coordinate transformations with certified transpose inverses; preserve inner products, squared distances, translations and round trips. **Outside this scope:** Construction of rotations, determinant orientation, geodetic projections, nonlinear coordinate changes and uncertain geometry. |
| Affine borehole trajectory segment geometry (`foundations.borehole-segments`) | pending · 7 statements | Arbitrary finite Cartesian affine segment, start/end/reversal, coordinate interval bounds, exact squared displacement, consistent subsegment interpolation and injective nondegenerate parameterization.. **Outside this scope:** Measured-depth construction, curved and surveyed trajectories, orientation/deviation uncertainty, coordinate reference systems and logging tool response.. |
| Affine unit-coordinate derivatives and logarithmic ratios (`foundations.unit-coordinate-derivatives`) | pending · 7 statements | Actual scalar derivative transformation under affine input/output coordinates and nonzero scale recovery; logarithmic ratio coordinate/inverse round trips, common nonzero scale invariance and logarithmic derivative on the nonzero domain.. **Outside this scope:** Type-level dimensioned calculus for general functions/tensors, positive-domain unit policy, dimensional Jacobian matrices, logarithmic uncertainties and integration units.. |

## Calibration & measurement

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Affine calibration and two standards (`calibration.affine`) | L2 · 12 statements | invertible affine sensors, two-standard fitting and exact error propagation. **Outside this scope:** nonlinear sensors, uncertain calibration distributions and instrument-specific models. |
| Deterministic gain/bias error envelope (`calibration.bounds`) | L2 · 2 statements | Exact correction error and deterministic absolute error envelope with uncertain gain and bias. **Outside this scope:** probability distributions of calibration parameters, lower bounds on estimated gain, correlated random calibration uncertainty. |
| Nonlinear response and saturation (`calibration.nonlinear`) | planned | Planned work item; no audited scope yet. |
| Drift, temperature and time-dependent calibration (`calibration.drift`) | planned | Planned work item; no audited scope yet. |
| Instrument transfer functions, bandwidth and sampling (`calibration.transfer`) | planned | Planned work item; no audited scope yet. |
| Time-zero, triggering and sensor latency (`calibration.timing`) | planned | Planned work item; no audited scope yet. |
| Sensor position, tilt, orientation and calibration (`calibration.orientation`) | planned | Planned work item; no audited scope yet. |
| Joint/hierarchical calibration uncertainty (`calibration.joint`) | planned | Planned work item; no audited scope yet. |
| Quadratic sensor, saturation and affine clock (`calibration.nonlinear-clock`) | pending · 8 statements | Strict monotonicity and injectivity of nonnegative-input quadratic response with positive gain and nonnegative curvature, clipping non-injectivity, affine time-difference correction. **Outside this scope:** Inverse implementation, noisy nonlinear calibration, full bounded response, temperature drift, time-base uncertainty, joint inference. |
| Affine clock networks and timing errors (`calibration.clock-networks`) | pending · 8 statements | Exact transfer between independently offset constant-rate clocks, round trips, composition, common-origin ambiguity and error bound under positive gain. **Outside this scope:** Time-varying clocks, stochastic clock uncertainty, synchronization protocols, latency estimation and timestamp discretization. |

## Probability, noise & uncertainty

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Scalar Gaussian objective and Poisson likelihood algebra (`probability.noise`) | L2 · 19 statements | Scalar Gaussian mean-dependent objective, scaling and shared covariance algebra, Poisson point probabilities, recurrence, zero-mean boundary and pooled exposure objective. **Outside this scope:** Gaussian and Poisson distribution normalization and moments, covariance matrices and full correlated likelihood, uncertain calibration probability model. |
| Decay ODE, attenuation and Poisson mass/moment (`probability.decay`) | L2 · 15 statements | Constant-rate decay differential equation and global differentiable solution uniqueness, cumulative population balance, narrow-beam attenuation ODE and layer composition, Poisson real mass normalization and first raw moment via infinite series. **Outside this scope:** Decay chains, detector transport, dead time and pile-up, formal probability measure and independence model, variance and general moments, Gaussian normalization. |
| Normalized Gaussian models and moments (`probability.gauss`) | planned | Planned work item; no audited scope yet. |
| Poisson variance, measures and independent counting (`probability.poisson`) | planned | Planned work item; no audited scope yet. |
| Full correlated likelihood and covariance matrices (`probability.cov`) | planned | Planned work item; no audited scope yet. |
| Robust, censored, missing and outlier observations (`probability.robust`) | planned | Planned work item; no audited scope yet. |
| Complex waveform and spectral likelihoods (`probability.complex`) | planned | Planned work item; no audited scope yet. |
| Uncertain forward inputs and model discrepancy (`probability.uncertain`) | planned | Planned work item; no audited scope yet. |
| Calibration, predictive checks and uncertainty validation (`probability.diagnostics`) | planned | Planned work item; no audited scope yet. |
| Finite posterior and Poisson variance (`probability.finite-posterior`) | pending · 11 statements | Real finite-state normalized posterior given nonzero evidence, positive evidence witness, support and likelihood scaling, bounded expectation, infinite Poisson second factorial/raw moment and central second moment. **Outside this scope:** Probability measure construction, conditional independence and Poisson joint/count process, continuous posterior normalization, MCMC and general covariance. |
| Centred normalized scalar Gaussian density (`probability.centred-gaussian`) | pending · 6 statements | Positive exponent coefficient, exact integral normalization via Mathlib, integrability, symmetry and density ratio. **Outside this scope:** Shift and scale moments, multivariate covariance, independent and correlated observations, measure-theoretic likelihood. |
| Factor covariance and propagated quadratic variance (`probability.covariance-factor`) | pending · 6 statements | Finite factor covariance A diag(s) A^T, symmetry, diagonal nonnegativity, factor action, quadratic variance, positive semidefiniteness and null directions for independent latent variance parameters. **Outside this scope:** Derivation from probability measures and independent random variables, general covariance factorization, full correlated likelihood and stable factorizations. |
| Censored interval residual and Huber loss (`probability.censored-robust-loss`) | pending · 13 statements | Interval residual zero set, endpoint behavior, translation invariance and Lipschitz bound, Huber objective symmetry, strict minimum for positive threshold and quadratic envelope. **Outside this scope:** Normalized robust/censored likelihoods, missingness mechanisms, vector Huber optimization, subgradient and differentiability at boundaries. |
| Finite conditional moments and total variance (`probability.finite-mixture-moments`) | pending · 9 statements | Finite normalized conditional laws, mean and centered variance properties, squared-loss decomposition, joint normalization, law of total expectation and law of total variance under the stated normalization.. **Outside this scope:** Measure-theoretic conditional expectation, continuous mixtures and full covariance tensor, hierarchical inference algorithms, stochastic calibration and empirical coverage.. |
| Circular complex Gaussian residual model (`probability.circular-complex-density`) | pending · 8 statements | Equal-precision independent real and imaginary residual density, rotation-invariant squared residual and density, positivity, conditional and iterated real Lebesgue integral normalization.. **Outside this scope:** Fubini/product-measure correspondence as a separate formal result, noncircular and correlated complex Gaussian laws, complex covariance and uncertain instrument phase.. |

## Inverse problems & identifiability

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Exact observational equivalence and features (`inverse.equiv`) | L2 · 15 statements | observation equivalence, feature identifiability and scalar tolerance sets. **Outside this scope:** statistical likelihood, posterior inference, quantitative resolution and general inverse algorithms. |
| Linear null spaces and measured features (`inverse.linear-id`) | L2 · 9 statements | Finite linear forward operators, null-space equivalence, affine background invariance and identifiable measured features. **Outside this scope:** quantitative singular values, approximate identifiability, nonlinear and spatial resolution. |
| Scalar ridge and two-variable quadratic inversion (`inverse.ridge`) | L2 · 17 statements | Finite scalar weighted quadratic and centred ridge minimizer, exact loss gap and squared error certificate, positive-definite two-parameter quadratic minimizer; uniqueness of two-variable minimizer and scalar Gaussian kernel factorization. **Outside this scope:** arbitrary-dimensional solvers, rank deficiency, constrained minimizers, Gaussian posterior normalization and covariance. |
| Numerical rank, SVD, resolution and approximate identifiability (`inverse.rank`) | planned | Planned work item; no audited scope yet. |
| Constrained inversion, bounds and NNLS (`inverse.constraints`) | planned | Planned work item; no audited scope yet. |
| Smoothness, sparsity, TV and structural regularization (`inverse.regularize`) | planned | Planned work item; no audited scope yet. |
| Gauss-Newton, LM and trust-region methods (`inverse.nonlinear`) | planned | Planned work item; no audited scope yet. |
| Gradient, quasi-Newton and proximal optimization (`inverse.opt`) | planned | Planned work item; no audited scope yet. |
| Initialization, multistart and coarse-to-fine solves (`inverse.initial`) | planned | Planned work item; no audited scope yet. |
| Partial identification, stability and uncertainty sets (`inverse.partial`) | planned | Planned work item; no audited scope yet. |
| Layer/object/shape, topology and transdimensional inversion (`inverse.objects`) | planned | Planned work item; no audited scope yet. |
| Fingerprint detection and matched model families (`inverse.fingerprints`) | planned | Planned work item; no audited scope yet. |
| Sensitivity, optimal survey design and active learning (`inverse.design`) | planned | Planned work item; no audited scope yet. |
| Joint and coupled multiphysics inversion (`inverse.joint-inverse`) | planned | Planned work item; no audited scope yet. |
| Time-lapse and dynamic inversion (`inverse.time-lapse`) | planned | Planned work item; no audited scope yet. |
| General finite-dimensional weighted ridge optimality (`inverse.finite-ridge`) | pending · 6 statements | Arbitrary finite real weighted least-squares objective, nonnegative weights including masked rows, positive isotropic ridge, exact gap and conditional normal-equation optimality and uniqueness. **Outside this scope:** Existence and construction of solution for general matrices, constrained minimization, general regularizer, robust/nonlinear inversion. |
| Separable box-constrained least squares (`inverse.box-projection`) | pending · 8 statements | Exact closed-interval projection feasibility and idempotence, variational inequality, squared loss gap, uniqueness and finite separable nonnegative-weight least squares minimum. **Outside this scope:** General coupled NNLS/box constraints, existence for nonlinear models, constrained iterative solvers and their convergence. |
| Coupled feasible quadratic variational inequality (`inverse.variational-quadratic`) | pending · 10 statements | Sufficiency of variational inequality for arbitrary specified feasible set, loss-gap/ridge bound and uniqueness, directional scaling and exact positive-curvature line minimization. **Outside this scope:** Necessity for convex feasible sets, existence, KKT multipliers, nonlinear objectives, general trust region and iterative optimization convergence. |
| Joint modality common-kernel identifiability (`inverse.joint-nullspaces`) | pending · 6 statements | Pair of independent finite linear observation modalities, joint equivalence iff common kernel, exact common-nullspace nonidentifiability and injectivity conditions, identifiable linear features. **Outside this scope:** Nonlinear and empirical coupling, resolution under noise, survey design, quantitative stability, time-varying calibration. |
| General rectangular regularization and common-nullspace uniqueness (`inverse.rectangular-regularizer`) | pending · 9 statements | Arbitrary finite rectangular data and regularizer matrices with nonnegative row weights; exact quadratic expansion, stationary optimum, common-kernel energy zero iff for positive weights and uniqueness under trivial common kernel.. **Outside this scope:** Existence, nonsmooth TV and sparsity, inequality feasibility and KKT conditions, nonlinear coupling, automatic regularization selection and solver convergence.. |
| Nonlinear residual-model mismatch and decrease certificate (`inverse.nonlinear-model-bound`) | pending · 5 statements | Finite weighted squared objective mismatch bound from supplied channelwise absolute remainder radii, guaranteed decrease, actual reduction bound and lower bound on positive predicted-reduction acceptance ratio.. **Outside this scope:** Deriving remainders for arbitrary forward maps, actual Gauss-Newton or LM step construction, trust-region update/convergence, nonsmooth and constrained nonlinear problems.. |
| Exact soft thresholding and separable L1 proximal minimization (`inverse.soft-threshold`) | pending · 10 statements | Exact real scalar soft thresholding with nonnegative penalty, subgradient certificate for positive penalty, squared-distance objective gap, unique minimizer, zero-penalty limit and separable finite-coordinate minimization.. **Outside this scope:** Coupled matrix L1 inverse, TV proximal map, ISTA/FISTA or ADMM convergence, complex/group sparsity, nonconvex regularizers.. |
| Weighted finite-graph total variation (`inverse.graph-tv`) | pending · 8 statements | Weighted graph anisotropic total variation, nonnegativity, orientation and translation invariance, absolute homogeneity, triangle inequality, convexity and zero variation iff edgewise constant for positive weights.. **Outside this scope:** Continuum isotropic TV, measure-valued derivatives, existence and convergence of TV solvers, adaptive mesh/refinement consistency.. |
| Exact line search in general finite quadratic objective (`inverse.exact-quadratic-line`) | pending · 9 statements | Scaling of finite data and regularizer operators, exact quadratic line restriction, stationary scalar step, curvature-weighted loss gap, strict decrease with nonzero cross term and global minimizer along a supplied positive-energy direction.. **Outside this scope:** Selection of the search direction, CG conjugacy/termination, nonlinear line search/trust region convergence, preconditioning and native arithmetic.. |

## Field equations & material physics

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Radial potential, DC flux and uniform sphere (`fields.radial`) | L2 · 17 statements | Radial inverse-distance potential derivative and source-free conservative flux, hemispherical DC source normalization and uniqueness of its coefficient, insulating-plane normal derivative, uniform-ball interior Poisson radial source, surface matching and exterior vertical gravity gradient. **Outside this scope:** Full 3D differential-operator correspondence, distributional source and boundary-value uniqueness, integration of arbitrary density, terrain and anisotropy. |
| Vector/tensor differential operators and integral identities (`fields.vector`) | planned | Planned work item; no audited scope yet. |
| General Laplace/Poisson boundary and source problems (`fields.pde`) | planned | Planned work item; no audited scope yet. |
| Green functions, fundamental solutions and distributions (`fields.green`) | planned | Planned work item; no audited scope yet. |
| Continuum conservation and constitutive laws (`fields.conserve`) | planned | Planned work item; no audited scope yet. |
| Layered-earth continuity and transfer matrices (`fields.layered`) | planned | Planned work item; no audited scope yet. |
| Elasticity, stress, strain and wave constitutive laws (`fields.elastic`) | planned | Planned work item; no audited scope yet. |
| Porosity, saturation and rock-physics mixing laws (`fields.porous`) | planned | Planned work item; no audited scope yet. |
| Archie/Waxman-Smits and electrical petrophysics (`fields.archie`) | planned | Planned work item; no audited scope yet. |
| Permittivity mixing, dispersion and effective media (`fields.em-mix`) | planned | Planned work item; no audited scope yet. |
| Elastic bounds, Gassmann and fluid substitution (`fields.moduli`) | planned | Planned work item; no audited scope yet. |
| Anisotropic and heterogeneous materials (`fields.anisotropy`) | planned | Planned work item; no audited scope yet. |
| Two-slab effective resistivity and normal-time ambiguity (`fields.slab-effective`) | pending · 15 statements | Uniform-current normal and uniform-field tangential two-slab resistivity, positive series/sheet coefficients, effective-resistivity contrast/order, homogeneous limit, normal travel time and thickness/slowness ambiguity. **Outside this scope:** Surface-electrode VES, arbitrary layers, transfer matrices, lateral fields and full 3D boundary-value uniqueness. |
| Finite layered steady series flux (`fields.series-flux`) | pending · 7 statements | Arbitrary finite set of constant positive thickness and conductivity series layers of equal area, prescribed drop and unique common flux, nonnegative dissipation, resistance equivalence; conditional thermal/hydraulic/electrical interpretation. **Outside this scope:** Multidimensional PDE, nonlinear materials, surface VES, arbitrary area and transient coupled flow. |
| Restricted Archie and two-endmember mixture (`fields.archie2-mixing`) | pending · 7 statements | Assumed Archie exponents two with positive parameters, porosity-saturation ambiguity, product recovery, convex two-endmember linear mixture and fraction recovery. **Outside this scope:** General Archie exponents and mineral-fluid empirical validity, Waxman-Smits, complex mixing laws, multi-phase and anisotropy. |
| Three-dimensional isotropic elastic stress and energy (`fields.elastic-symmetric-energy`) | pending · 9 statements | Full six-component symmetric strain tensor, deviatoric trace, bulk/shear energy, positivity, stress work and reciprocity, hydrostatic and pure-shear limits. **Outside this scope:** General anisotropic elasticity, tensor calculus, continuum balance, elastic wave PDE, Gassmann and nonlinear mechanics. |
| Orthogonal anisotropic constitutive response (`fields.anisotropic-principal-flux`) | pending · 5 statements | Symmetric finite constitutive tensor from orthogonal principal axes, reciprocity, positive energy and definiteness, isotropic limit. **Outside this scope:** General anisotropic tensor field calculus, spatial variation, interfaces, nonlinear material laws, full PDE solutions and inversion. |
| Variable-conductivity 1D continuum boundary-value solution (`fields.continuum-flux`) | pending · 9 statements | Actual real derivative and conserved flux for a supplied differentiable resistance primitive with derivative 1/k; two-boundary construction and uniqueness among differentiable constant-flux solutions with nonzero resistance difference.. **Outside this scope:** Existence of a resistance primitive for arbitrary coefficients, weak interfaces and discontinuities, multidimensional elliptic PDEs, source distributions and boundary conditions beyond the stated one-dimensional problem.. |
| Cartesian quadratic potential, actual gradient and Laplacian (`fields.quadratic-field`) | pending · 8 statements | Actual coordinate derivatives and second coordinate derivatives for an arbitrary real Cartesian quadratic potential including mixed terms; constant Laplacian, harmonic iff condition and mixed xy derivative equality.. **Outside this scope:** General smooth vector/tensor fields, curl identities in generality, integral identities, arbitrary boundary solutions, distributions and non-polynomial fundamental solutions.. |

## DC resistivity & induced polarization

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Homogeneous four-electrode DC and inverse (`electrical.dc`) | L2 · 11 statements | homogeneous surface point-source law, superposition, reciprocal transfer and algebraic inverse. **Outside this scope:** continuum PDE and point-source boundary derivation, realizability of distance geometry, layered media. |
| 1D VES and layered DC forward/inverse (`electrical.dc-layers`) | planned | Planned work item; no audited scope yet. |
| 2D/2.5D ERT and topography (`electrical.ert2`) | planned | Planned work item; no audited scope yet. |
| 3D ERT, irregular and borehole surveys (`electrical.ert3`) | planned | Planned work item; no audited scope yet. |
| Anisotropic DC and complex geometries (`electrical.dc-anis`) | planned | Planned work item; no audited scope yet. |
| Time-domain induced polarization (`electrical.ip-time`) | planned | Planned work item; no audited scope yet. |
| Spectral IP, complex resistivity and Cole-Cole/Debye (`electrical.ip-spec`) | planned | Planned work item; no audited scope yet. |
| Self-potential and electrokinetic sources (`electrical.sp`) | planned | Planned work item; no audited scope yet. |
| Mise-a-la-masse and capacitive resistivity (`electrical.dc-special`) | planned | Planned work item; no audited scope yet. |
| Electrical time-lapse and monitoring (`electrical.dc-tl`) | planned | Planned work item; no audited scope yet. |
| Single Debye complex reciprocal (`electrical.single-debye`) | pending · 9 statements | Algebraic in-phase and quadrature for 1/(1+i omega tau), inversion, positive real and passive modulus, product recovery and frequency-time tradeoff. **Outside this scope:** General complex resistivity/conductivity, relaxation ODE and causality derivation, distributed Cole-Cole, measured IP and instrument transfer. |
| Layered scalar DC spectral transfer (`electrical.layered-spectral-transfer`) | pending · 11 statements | Positive scalar spectral impedance transfer for t in [0,1], zero/thick/homogeneous limits, bounds, monotonicity in load and finite layer-stack positivity/homogeneous reduction. **Outside this scope:** Derivation of t=tanh(kh) from potential/flux matching, Hankel integration, surface electrode Green functions, layer inversion and arbitrary geometries. |
| Finite nonnegative spectral IP relaxation mixture (`electrical.debye-mixture`) | pending · 7 statements | Finite Debye mixture real and imaginary response, DC value, passive signs, weight superposition and frequency-time ambiguity. **Outside this scope:** Continuous relaxation spectra, general Cole-Cole complex powers, time-domain IP, dispersion PDE and inversion. |

## Gravity & gravity gradiometry

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Exterior uniform sphere and mass ambiguity (`gravity.sphere`) | L2 · 14 statements | assumed uniform exterior sphere law, mass and known-radius density recovery, ambiguity. **Outside this scope:** Newton potential integral derivation, general spatial density models and depth inference. |
| Slabs, cylinders, prisms, polygons and ellipsoids (`gravity.analytic`) | planned | Planned work item; no audited scope yet. |
| Spatially varying density and tesseroids (`gravity.density`) | planned | Planned work item; no audited scope yet. |
| Gravity vector, tensors and gradiometry (`gravity.gradient`) | planned | Planned work item; no audited scope yet. |
| Tides, drift, latitude, elevation and terrain corrections (`gravity.correct`) | planned | Planned work item; no audited scope yet. |
| Continuation, regional/residual and equivalent sources (`gravity.continue`) | planned | Planned work item; no audited scope yet. |
| 2D/3D density, depth, shape and cavity inversion (`gravity.invert`) | planned | Planned work item; no audited scope yet. |
| Cartesian potential gradient and dipole kernel algebra (`gravity.cartesian-kernel`) | pending · 6 statements | Three actual coordinate derivatives of the inverse-distance point potential away from the origin; algebraic vector dipole component axial/equatorial limits and source linearity. **Outside this scope:** Full multivariate differential and distributional source correspondence, body integration, vector magnetic potential derivation and field boundaries. |
| Infinite slab planar Poisson model (`gravity.planar-slab`) | pending · 9 statements | Actual one-dimensional derivatives of interior/exterior potentials, reduced uniform planar Poisson source, surface potential and field matching, areal-mass recovery and thickness-density equivalence. **Outside this scope:** Finite slabs, prisms and general spatial densities, distributional full PDE and boundary-value uniqueness, instrument corrections. |

## Magnetics

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Axial dipole and scaled-moment ambiguity (`magnetics.axial`) | L2 · 10 statements | assumed ideal axial dipole law, moment recovery at known distance and scaled-moment identifiability. **Outside this scope:** vector dipole derivation, spatial surveys, distributed magnetization. |
| Full vector dipole, arbitrary orientations and gradients (`magnetics.vector`) | planned | Planned work item; no audited scope yet. |
| Prisms, spheres and distributed magnetization (`magnetics.bodies`) | planned | Planned work item; no audited scope yet. |
| Induced and remanent magnetization, demagnetization (`magnetics.induced`) | planned | Planned work item; no audited scope yet. |
| Susceptibility, hysteresis, viscosity and frequency (`magnetics.hyst`) | planned | Planned work item; no audited scope yet. |
| Diurnal/background, orientation and platform corrections (`magnetics.correct`) | planned | Planned work item; no audited scope yet. |
| TMI, vector/tensor and 3D magnetic inversion (`magnetics.invert`) | planned | Planned work item; no audited scope yet. |
| Linear principal-axis demagnetization (`magnetics.demag-axis`) | pending · 8 statements | Scalar principal-axis uniformly magnetized ellipsoid constitutive solution and uniqueness, positivity, demagnetization bound, susceptibility recovery and remanence ambiguity. **Outside this scope:** Derivation of ellipsoid demagnetizing factors, vector anisotropic susceptibility, interacting bodies, hysteresis, spatial inversion. |
| Finite-coordinate dipole receiver coupling and reciprocity (`magnetics.dipole-receiver`) | pending · 7 statements | Ideal prescribed-axis point-dipole vector kernel, projected receiver coupling, reciprocity, axis reversal, axial and transverse limits, receiver null directions and inverse-cube scaling.. **Outside this scope:** Derivation from magnetostatic PDE and source distributions, finite coils and complex conductive secondary field, gradient tensor, distributed magnetization and inverse surveys.. |

## Seismic & elastic waves

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Ideal head-wave branch and intercept inverse (`seismic.head`) | L2 · 11 statements | assumed two-layer head-wave branch, positive critical factor, algebraic depth and branch intersection. **Outside this scope:** Snell-law ray derivation, minimum admissible head-wave offset, multilayer first-arrival selection. |
| Snell geometry and two-layer minimum-time rays (`seismic.rays`) | L2 · 18 statements | Positive critical direction, Snell horizontal slowness, upper-leg geometry, projection inequality and attained global minimum among broken paths along a planar interface, admissible head-wave offset and crossover, correspondence to existing ideal head-wave branch. **Outside this scope:** General eikonal derivation, rays not in this broken-path family, multilayer/dipping interfaces, full wave equations and mode conversion. |
| Multilayer, dipping and anisotropic first arrivals (`seismic.multi`) | planned | Planned work item; no audited scope yet. |
| Probabilistic first-arrival and phase picking (`seismic.pick`) | planned | Planned work item; no audited scope yet. |
| Ray/eikonal travel-time tomography (`seismic.tomography`) | planned | Planned work item; no audited scope yet. |
| Reflection, transmission, AVO and mode conversion (`seismic.reflection`) | planned | Planned work item; no audited scope yet. |
| NMO, stacking, migration and diffraction imaging (`seismic.imaging`) | planned | Planned work item; no audited scope yet. |
| Acoustic/elastic wave propagation and attenuation (`seismic.wave`) | planned | Planned work item; no audited scope yet. |
| Full waveform inversion and source estimation (`seismic.fwi`) | planned | Planned work item; no audited scope yet. |
| Rayleigh/Love dispersion, MASW/SASW/ReMi (`seismic.surface`) | planned | Planned work item; no audited scope yet. |
| Ambient noise, SPAC and HVSR (`seismic.ambient`) | planned | Planned work item; no audited scope yet. |
| Downhole, crosshole, VSP and DAS (`seismic.borehole`) | planned | Planned work item; no audited scope yet. |
| Seismoelectric and coupled-wave methods (`seismic.coupled`) | planned | Planned work item; no audited scope yet. |
| Normal-incidence acoustic pressure interface (`seismic.normal-acoustic-interface`) | pending · 5 statements | Positive scalar acoustic impedances, pressure/particle velocity continuity, unique amplitudes, lossless power conservation. **Outside this scope:** Oblique incidence, elastic mode conversion, multiple layers and arbitrary wave equations. |
| Fixed-ray slowness tomography (`seismic.fixed-ray-tomography`) | pending · 6 statements | Finite piecewise constant slowness and fixed path-length matrix, nonnegative monotone travel times, homogeneous reduction, time-lapse difference and invisible-cell/null-direction ambiguity. **Outside this scope:** Eikonal solution, ray tracing/refraction and geometry changes, inversion with noise, uniqueness or resolution in realistic surveys. |
| Multilayer planar-interface ray minimization (`seismic.multilayer-critical-rays`) | pending · 6 statements | Finite leg family with shared horizontal slowness, lower bound and attained global minimum over the specified broken paths, physical admissibility and offset slope. **Outside this scope:** All ray branches, general eikonal fields, dipping/anisotropic layers, full wave modes, travel time selection and multilayer inversion. |
| Unique physical homogeneous Rayleigh secular root (`seismic.rayleigh-root`) | pending · 9 statements | Existence and uniqueness of the nonzero subsonic Rayleigh secular root for the homogeneous isotropic model with squared shear/compressional speed ratio in [0,1/2], polynomial monotonicity and equivalence to the unsquared equation without extraneous zero/squared roots.. **Outside this scope:** Derivation from traction-free elastic half-space equations, layered/dispersive Rayleigh and Love modes, anisotropy, attenuation and inverse dispersion measurements.. |
| Actual reduced elastic traveling-wave second derivatives (`seismic.elastic-plane-wave-pde`) | pending · 9 statements | Positive isotropic longitudinal modulus, shear/compressional speed-squared formulas and modulus recovery with known density, actual first and second derivatives of a traveling differentiable profile, reduced 1D displacement wave equation with rho*v^2=M.. **Outside this scope:** Vector Navier equations, traction conditions, general elastic fields, mode conversion, source/receiver Green functions and FWI convergence.. |

## GPR & electromagnetic methods

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Ideal zero-offset GPR time and depth inverse (`em.gpr`) | L2 · 11 statements | assumed zero-offset travel-time law, calibrated inverse, timing ambiguity and differential depth. **Outside this scope:** Maxwell wave derivation, finite offsets, dispersion and antenna response. |
| Lossless plane waves and normal-incidence interface (`em.plane`) | L2 · 18 statements | Actual first derivatives of arbitrary differentiable forward transverse plane waves satisfying the reduced lossless Faraday and Ampere-Maxwell equations, dispersion/impedance, unique normal-incidence electric coefficients, power conservation, GPR timing and axial dipole potential derivative. **Outside this scope:** Unrestricted vector Maxwell PDEs, source distributions, reflected wave derivative proof, conductive/dispersive media, full vector dipole field, antenna response and numerical solvers. |
| Full vector Maxwell equations, sources and boundaries (`em.maxwell`) | planned | Planned work item; no audited scope yet. |
| Conductive and dispersive wave propagation (`em.lossy`) | planned | Planned work item; no audited scope yet. |
| GPR finite-offset hyperbolas, CMP and layers (`em.gpr-offset`) | planned | Planned work item; no audited scope yet. |
| Antenna coupling, direct/air wave and time-zero removal (`em.gpr-antenna`) | planned | Planned work item; no audited scope yet. |
| GPR migration, deconvolution and permittivity imaging (`em.gpr-image`) | planned | Planned work item; no audited scope yet. |
| FDEM / Slingram low-induction and full models (`em.fdem`) | planned | Planned work item; no audited scope yet. |
| FDEM height, tilt, phase and coil geometries (`em.fdem-geometry`) | planned | Planned work item; no audited scope yet. |
| TEM layered earth, loops and arbitrary waveforms (`em.tem`) | planned | Planned work item; no audited scope yet. |
| 2D/3D EM, airborne and borehole models (`em.em3`) | planned | Planned work item; no audited scope yet. |
| MT/AMT, impedance and apparent resistivity (`em.mt`) | planned | Planned work item; no audited scope yet. |
| VLF, RMT, CSAMT and controlled-source EM (`em.vlf`) | planned | Planned work item; no audited scope yet. |
| Joint conductivity, susceptibility and permittivity inversion (`em.em-joint`) | planned | Planned work item; no audited scope yet. |
| Ideal homogeneous monostatic moveout (`em.monostatic-moveout`) | pending · 7 statements | Homogeneous point-reflector two-way travel-time hyperbola, squared moveout, nonnegative depth and positive slowness identifiable at two distinct squared offsets. **Outside this scope:** Unknown time zero, bistatic/CMP separation, layered and dispersive media, antenna, actual picking and migration. |
| Quasi-static homogeneous MT impedance (`em.mt-halfspace`) | pending · 7 statements | Real and imaginary parts of the chosen positive branch of the reduced half-space impedance equation, magnitude, apparent resistivity recovery and skin-depth relation for positive parameters. **Outside this scope:** Derivation from vector conductive Maxwell boundary conditions, layered complex impedances, tensor/anisotropic MT and finite-frequency displacement currents. |
| Reflected transverse Maxwell wave (`em.backward-plane-wave`) | pending · 8 statements | Backward phase and magnetic sign, actual time and space derivatives satisfying both reduced lossless Maxwell equations for arbitrary differentiable waveform. **Outside this scope:** Full vector Maxwell PDE, sources, lossy/dispersive media, layered transfer and boundary-value uniqueness. |
| Passive real normal-incidence reflection stacks (`em.passive-reflection-stack`) | pending · 10 statements | Positive-impedance real interface reflection, reverse sign and matched limit, passive real fractional-linear recursion with supplied nonnegative return factor at most one, finite stack bounded in magnitude below one.. **Outside this scope:** Complex phase and lossy transfer matrices, derivation of the propagation factor and recursion from full field matching, oblique incidence and mode conversion, general waveforms and inverse layered solver.. |
| Passive conductive homogeneous dispersion branch (`em.conductive-dispersion`) | pending · 10 statements | Nonnegative real and imaginary parts of the square-root dispersion branch for A+iB with B nonnegative; exact real and imaginary relations, phase at least attenuation for A nonnegative, lossless limit and passive exponential decay.. **Outside this scope:** Derivation of the dispersion relation from conductive Maxwell PDEs, complex field differentiation, dispersion across frequency and layers, full source and boundary problems.. |
| Complex two-wave layer-port transfer (`em.complex-layer-port`) | pending · 10 statements | Complex homogeneous two-wave field-amplitude decomposition and reconstruction, reciprocal propagation factors, port transfer correspondence, unit determinant, matched wave and zero-thickness limits, and impedance transformation when the relevant denominator and load magnetic amplitude are nonzero.. **Outside this scope:** Full conductive Maxwell derivation, determination of impedance and exponential factors from physical frequency/thickness, stable long-stack recursion, passivity and arbitrary source/receiver coils.. |
| Ideal low-induction cumulative depth weighting (`em.lin-depth-weights`) | pending · 12 statements | Prescribed ideal vertical/horizontal dipole low-induction cumulative depth response functions on nonnegative normalized depth, positivity and monotonicity, layer weight nonnegativity, telescoping layer partition and homogeneous response with residual half-space weight.. **Outside this scope:** Derivation from conductive Maxwell/coil geometry, height and tilt, finite induction numbers, multifrequency complex response and inverse layered identifiability.. |

## Radiometrics & particle methods

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Decay, half-life and ideal count-mean inverse (`radiometry.rates`) | L2 · 16 statements | constant-rate decay formula, half-life, rate recovery and ideal count-mean identifiability. **Outside this scope:** decay ODE derivation and uniqueness, Poisson distribution, detector transport, dead time. |
| Decay chains, equilibrium and abundance/activity (`radiometry.chains`) | planned | Planned work item; no audited scope yet. |
| Photon transport, scattering and attenuation buildup (`radiometry.transport`) | planned | Planned work item; no audited scope yet. |
| Energy calibration, resolution, efficiency and dead time (`radiometry.detector`) | planned | Planned work item; no audited scope yet. |
| Gamma spectra, peak fitting and K/eU/eTh unmixing (`radiometry.spectra`) | planned | Planned work item; no audited scope yet. |
| Airborne height, terrain, water/snow and radon corrections (`radiometry.airborne`) | planned | Planned work item; no audited scope yet. |
| Full-spectrum inversion and spatial radiometric surveys (`radiometry.spectral-inverse`) | planned | Planned work item; no audited scope yet. |
| Gamma-gamma, neutron, activation and cosmic-neutron methods (`radiometry.nuclear`) | planned | Planned work item; no audited scope yet. |
| Muon transmission and density imaging (`radiometry.muon`) | planned | Planned work item; no audited scope yet. |
| Nonparalyzable dead-time mean-rate correction (`radiometry.nonparalyzable-rate`) | pending · 8 statements | Ideal nonparalyzable rate model, physical domain and saturation, exact inverse/injectivity and correction error amplification. **Outside this scope:** Derivation from renewal process, recorded count distribution, paralyzable model, spectra, pile-up and real detector response. |
| Two-isotope constant-rate decay chain (`radiometry.two-isotope-chain`) | pending · 6 statements | Parent and daughter initial values and actual ODE derivatives for distinct constant rates, algebraic population conservation including removed population. **Outside this scope:** Equal-rate limiting formula, nonnegativity and uniqueness for the daughter, branching chains, stochastic detector transport and nuclear equilibrium models. |
| Finite spectral count response and unmixing (`radiometry.spectral-count-model`) | pending · 9 statements | Finite nonnegative channel response, exposure/background, total expected signal and efficiency conservation, nullspace ambiguity, exact injective unmixing and efficiency-activity tradeoff. **Outside this scope:** Stochastic count law with dead-time/pile-up, detector transport, energy calibration, continuum spectra, inference under noise and spatial survey inversion. |
| Finite path attenuation and column-mass ambiguity (`radiometry.finite-column-attenuation`) | pending · 8 statements | Finite cell column mass under constant effective attenuation coefficient, nonnegative/passive transmission, monotone density dependence, superposition and exact log recovery, equivalence iff same column mass. **Outside this scope:** Actual muon energy-loss and transport, scattering/build-up, energy-dependent cross-sections, detector response and density tomography. |
| Equal-rate parent-daughter population ODE (`radiometry.equal-rate-decay`) | pending · 6 statements | Analytic equal-rate daughter population, initial value, actual product-rule differential equation, nonnegative populations on physical domains, derivative of total population and degenerate zero-rate/parent limits.. **Outside this scope:** General branching decay networks, uniqueness of the coupled equal-rate system as a whole, long-chain equilibrium, stochastic decay counts and detector transport.. |
| Subprobability photon detector response matrix (`radiometry.single-event-response`) | pending · 7 statements | Finite nonnegative response and source expectations, column efficiency, count loss balance and bound for single-event detection, perfect efficiency, invisible-source null direction and response/source scaling ambiguity.. **Outside this scope:** Physical photon transport, event independence, actual counting law after detection, energy-dependent efficiency calibration, pile-up, multiple counts and field detector validation.. |

## NMR, hydrology, thermal & geotechnical

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Surface/borehole NMR, Bloch and relaxation (`other.nmr`) | planned | Planned work item; no audited scope yet. |
| NMR coil sensitivity and multiexponential inversion (`other.nmr-inv`) | planned | Planned work item; no audited scope yet. |
| Darcy flow, Richards equation and hydraulic properties (`other.hydro`) | planned | Planned work item; no audited scope yet. |
| Advection, diffusion, tracers and reactive transport (`other.tracer`) | planned | Planned work item; no audited scope yet. |
| Heat conduction, advection, temperature and geothermal (`other.thermal`) | planned | Planned work item; no audited scope yet. |
| Freeze-thaw, thermal monitoring and borehole/DTS (`other.freeze`) | planned | Planned work item; no audited scope yet. |
| Geomechanics, rock stress, poroelasticity and consolidation (`other.geotech`) | planned | Planned work item; no audited scope yet. |
| Slope/fracture and coupled THMC models (`other.slope`) | planned | Planned work item; no audited scope yet. |
| Borehole logs, geometry, fluid and formation properties (`other.borehole`) | planned | Planned work item; no audited scope yet. |
| GNSS, InSAR, LiDAR, tilt and strain (`other.geodesy`) | planned | Planned work item; no audited scope yet. |
| Acoustic, ultrasonic, sonar and related sensing (`other.acoustic`) | planned | Planned work item; no audited scope yet. |
| Optical, hyperspectral and microwave observations (`other.remote`) | planned | Planned work item; no audited scope yet. |
| Longitudinal relaxation and inversion recovery (`other.longitudinal-nmr`) | pending · 6 statements | Constant equilibrium longitudinal relaxation ODE, global differentiable solution uniqueness, semigroup and ideal inversion recovery null. **Outside this scope:** Full vector Bloch precession and RF drive, transverse dephasing, instrument response and multiexponential inversion. |
| Two-cell conservative heat/scalar exchange (`other.two-cell-exchange`) | pending · 8 statements | Two well-mixed positive-capacity control volumes with symmetric exchange, extensive conservation, constant equilibrium, convex updates, maximum principle and difference contraction under explicit step restrictions. **Outside this scope:** General multidimensional finite-volume transport, sources, advection, continuum consistency/convergence and nonlinear constitutive laws. |
| Confined homogeneous radial Darcy flow (`other.radial-darcy`) | pending · 7 statements | Logarithmic head in a homogeneous confined aquifer, actual derivative away from zero radius, conservation of signed radial discharge, monotonicity on positive radii, transmissivity recovery and flow/transmissivity scale ambiguity.. **Outside this scope:** Transient well response, heterogeneous or unsaturated flow, source distribution, finite well geometry, groundwater transport PDEs and realistic uncertainty.. |
| Finite exponential relaxation mixtures and amplitude identifiability (`other.relaxation-spectrum`) | pending · 8 statements | Finite nonnegative mixture decay and monotonicity for nonnegative rates, equal-rate aggregation, distinct fixed two-rate amplitude identifiability from zero and positive time samples, explicit equal-rate ambiguity.. **Outside this scope:** Unknown rates, continuous relaxation-time distributions, coil sensitivity, full Bloch equations and noise-dependent stability.. |
| Homogeneous transverse Bloch precession (`other.bloch-precession`) | pending · 9 statements | Actual scalar derivatives of homogeneous-field undamped transverse precession, initial conditions, signed rotation ODE, transverse squared-norm conservation, zero-frequency limit and composition of rotations.. **Outside this scope:** RF pulses, spatially varying field, rotating-frame conventions, joint T1/T2 relaxation and full vector Bloch solver.. |
| Periodic half-space thermal response and heat equation (`other.thermal-harmonic`) | pending · 8 statements | Prescribed real harmonic half-space temperature profile with actual time derivative, first and second spatial derivatives, reduced homogeneous heat equation when w=2*alpha*k^2, surface value and exponential amplitude envelope.. **Outside this scope:** Initial/boundary-value uniqueness, heterogeneity, transient conduction/advection, temperature-dependent properties, phase change and sensor geometry.. |
| Cartesian baseline and line-of-sight identifiability (`other.cartesian-los-baseline`) | pending · 6 statements | Finite Cartesian displacement baselines, common translation cancellation, reversal and chain identities, linear line-of-sight response, null-displacement ambiguity and affine observation-map baseline correspondence.. **Outside this scope:** Ellipsoid and CRS conversion, GNSS orbit/clock/atmosphere models, InSAR phase wrapping, uncertainty propagation, surface strain tensors and field displacement inversion.. |

## Signals, transforms & deconvolution

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Discrete convolution, adjoint and boundary conventions (`signals.conv`) | planned | Planned work item; no audited scope yet. |
| DFT/FFT normalization, inverse and Parseval (`signals.dft`) | planned | Planned work item; no audited scope yet. |
| NUFFT, Lomb-Scargle and irregular sampling (`signals.nonuniform`) | planned | Planned work item; no audited scope yet. |
| STFT, wavelets and time-frequency analysis (`signals.tf`) | planned | Planned work item; no audited scope yet. |
| FIR/IIR, dewow, filters and stable transfer functions (`signals.filter`) | planned | Planned work item; no audited scope yet. |
| Correlation, matched filters and delay estimation (`signals.corr`) | planned | Planned work item; no audited scope yet. |
| Interpolation, resampling, anti-aliasing and gaps (`signals.resample`) | planned | Planned work item; no audited scope yet. |
| Wiener, Tikhonov, sparse and blind deconvolution (`signals.deconv`) | planned | Planned work item; no audited scope yet. |
| PCA/SVD, low-rank and background removal (`signals.svd`) | planned | Planned work item; no audited scope yet. |
| Peak, edge, change-point and waveform detection (`signals.picking`) | planned | Planned work item; no audited scope yet. |
| Frequency-wavenumber and polarization analysis (`signals.fk`) | planned | Planned work item; no audited scope yet. |
| Reproducible processing graph and raw-data provenance (`signals.provenance`) | planned | Planned work item; no audited scope yet. |
| Finite-window convolution, adjoint and zero-loss ambiguity (`signals.conv-window`) | pending · 14 statements | Finite rectangular zero-padded signed-lag convolution, linearity, delta identity, causal support, reflected-kernel transpose, null-direction ambiguity and positive-penalty zero-loss uniqueness. **Outside this scope:** Circular/full FFT conventions, arbitrary-grid signals, general regularized minimizer existence/solution, blind deconvolution and floating-point bounds. |
| Exact-rational finite-window convolution reference (`signals.conv-rational`) | pending · 5 statements | Executable exact-rational finite-window convolution, real cast correspondence, empty input, delta and causal two-tap fixtures. **Outside this scope:** Optimized convolution, FFT correspondence, large-array storage/performance, floating-point/native implementation. |
| Convex stencil stability and background projection (`signals.convex-stencil`) | pending · 8 statements | Normalized finite nonnegative weighted average, monotonicity and max-norm perturbation bound, affine two-point interpolation and weighted background subtraction projection. **Outside this scope:** Frequency response, signed filters, irregular resampling with anti-aliasing, FFT convolution, deconvolution and nonlinear processing. |
| Exact cyclic DFT and inverse convention (`signals.cyclic-dft`) | pending · 6 statements | Mathlib exact finite cyclic complex DFT, inverse roundtrip, DC component, linearity, injectivity, and double transform identity. **Outside this scope:** Hermitian Parseval norm, convolution theorem, FFT complexity/implementation, arbitrary nonuniform transforms and native numerical error. |
| First-order recursive filter error propagation (`signals.recursive-filter-stability`) | pending · 8 statements | Exact scalar causal recurrence, fixed point, finite-step initial error, input/initial perturbation bound and invariant error envelope. **Outside this scope:** General IIR/FIR transfer, frequency domain, high-order state-space realization, deconvolution and floating-point stability. |
| Real diagonal spectral Tikhonov inverse (`signals.diagonal-tikhonov`) | pending · 9 statements | Real diagonal spectral filter with positive ridge; normal equation, exact loss gap and unique scalar optimum, zero modes, exact unregularized inverse when nonzero, filter gain bound and resolution fraction; finite separable optimum.. **Outside this scope:** Constructing an SVD or FFT basis, complex spectral adjoints and convolution correspondence, non-diagonal penalties, sparse/blind inverse, algorithm and finite-precision convergence.. |
| Known-template least-squares amplitude and orthogonal residual (`signals.matched-template`) | pending · 7 statements | Finite real template amplitude with nonzero squared norm, exact normal equation and loss gap, optimal amplitude, orthogonal residual, exact scaled-template recovery and Cauchy-Schwarz score bound.. **Outside this scope:** Unknown shift/phase or template family search, noise distribution and detection thresholds, multiple templates, blind deconvolution and probabilistic picking.. |
| Signed-lag finite-window correlation (`signals.signed-window-correlation`) | pending · 7 statements | Finite signed-lag real correlation with externally zero-extended template, reflected-kernel convolution correspondence, bilinearity, shift identity, self zero-lag energy and invariance to constant data background for zero-sum shifted template.. **Outside this scope:** Normalized/complex correlation, stationary stochastic noise and false-alarm probabilities, delay estimation and sub-sample interpolation, unknown waveform alignment.. |

## Numerical algorithms & certified solvers

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Exact rational scalar solve and ridge reference (`numerical.rational`) | L3 · 21 statements | Executable checked rational linear/affine solve, real linear equation correspondence, bounded correction error, list sufficient statistics and exact unique scalar ridge minimizer with input rejection. **Outside this scope:** binary floating-point error, native correspondence, resource complexity, full mapping of list ridge to the real finite-index model, general matrix inversion. |
| Exact rational bisection and root error (`numerical.bisect`) | L3 · 14 statements | Executable rational sign-bracket bisection with validity, width contraction, retention and midpoint error for an existing rational root of a strictly increasing exact oracle. **Outside this scope:** existence of rational or real roots from sign brackets alone, interval-certified transcendental evaluation, finite precision, native execution. |
| Interval arithmetic and transcendental enclosures (`numerical.interval`) | planned | Planned work item; no audited scope yet. |
| Certified numerical quadrature and integration error (`numerical.quad`) | planned | Planned work item; no audited scope yet. |
| Bessel, Hankel, Legendre and special functions (`numerical.special`) | planned | Planned work item; no audited scope yet. |
| General dense/sparse linear system solvers (`numerical.linear`) | planned | Planned work item; no audited scope yet. |
| Residual, conditioning and a posteriori error bounds (`numerical.residual`) | planned | Planned work item; no audited scope yet. |
| Matrix-free CG, GMRES, MINRES and preconditioning (`numerical.krylov`) | planned | Planned work item; no audited scope yet. |
| Grids, meshes, interpolation and boundary conditions (`numerical.grid`) | planned | Planned work item; no audited scope yet. |
| Discrete gradients, divergence, curl and conservation (`numerical.diff`) | planned | Planned work item; no audited scope yet. |
| Finite differences and FDTD (`numerical.fd`) | planned | Planned work item; no audited scope yet. |
| Finite volume methods and conservative fluxes (`numerical.fv`) | planned | Planned work item; no audited scope yet. |
| Finite elements and variational discretization (`numerical.fem`) | planned | Planned work item; no audited scope yet. |
| Boundary elements and integral operators (`numerical.bem`) | planned | Planned work item; no audited scope yet. |
| ODE time integration and stability (`numerical.ode`) | planned | Planned work item; no audited scope yet. |
| PDE stability, consistency and convergence (`numerical.pde`) | planned | Planned work item; no audited scope yet. |
| Adaptive discretization and multigrid (`numerical.adaptive`) | planned | Planned work item; no audited scope yet. |
| Discrete adjoints, sensitivities and implicit differentiation (`numerical.adjoint`) | planned | Planned work item; no audited scope yet. |
| Reference/native numerical error composition (`numerical.errors`) | planned | Planned work item; no audited scope yet. |
| Real midpoint integral error and sample-error bounds (`numerical.midpoint-bound`) | pending · 6 statements | Real interval integral midpoint panel with certified Lipschitz pointwise bound, conservative L*(b-a)^2/2 radius, exact constants and sample-error propagation. **Outside this scope:** Composite/adaptive quadrature, sharper Lipschitz constants, certified derivative and transcendental oracles, general nonintegrable inputs. |
| Two-by-two algebraic solve and residual bounds (`numerical.linear2`) | pending · 7 statements | Nonsingular two-by-two Cramer equations over a field, uniqueness, residual identities and componentwise real a posteriori bounds. **Outside this scope:** Arbitrary-dimensional/sparse systems, rank-deficient solution sets, normwise conditioning and floating-point analysis. |
| Exact-rational certified midpoint panel (`numerical.midpoint-reference`) | pending · 9 statements | Executable checked rational midpoint and panel estimate with nonnegative radius, input rejection, real correspondence and conditional real integral certificate given exact midpoint value and Lipschitz bound. **Outside this scope:** Computing certificates for arbitrary functions, composite/adaptive integration, transcendental enclosures and native error. |
| Exact-rational two-by-two solve and error certificate (`numerical.linear2-reference`) | pending · 10 statements | Executable exact-rational nonsingular 2x2 solve with singular rejection, soundness/completeness, cast correspondence and real componentwise residual certificates. **Outside this scope:** General dense/sparse factorizations, near-singular input perturbations, numerical complexity, binary floating point and native refinement. |
| Finite rectangular matrix adjoints and normal energy (`numerical.finite-operators`) | pending · 8 statements | Arbitrary finite real rectangular linear operator transpose, Euclidean pairing, positive-semidefinite normal operator and null-space equivalence. **Outside this scope:** Complex adjoints, weighted metric operators, eigenvalues, SVD, linear solve and conditioning. |
| Graph incidence, conservative flux and energy (`numerical.graph-flux`) | pending · 8 statements | Finite oriented graph with head-positive incidence adjoint, zero net divergence, weighted graph Laplacian energy and edgewise equality for zero energy at positive weights. **Outside this scope:** Continuum PDE consistency, boundary treatment, grid/mesh geometry, global connectedness proof, convergence, full FEM/FVM. |
| Real centre-radius enclosure algebra (`numerical.real-enclosure`) | pending · 6 statements | Real balls with nonnegative radii, addition, negation, multiplication enclosure and exclusion of zero. **Outside this scope:** Division enclosure and interval transcendental functions, outward rounding, executable reference and IEEE correspondence. |
| Explicit diffusion stencil and scalar Euler stability (`numerical.diffusion-step`) | pending · 9 statements | Exact real three-point explicit diffusion stencil, CFL-dependent maximum principle and max norm stability, unique implicit scalar decay update and contraction, explicit decay positivity. **Outside this scope:** Grid boundary closure, time integration global error, consistency/convergence to PDE, implicit sparse diffusion and general ODE solvers. |
| Composite real-integral midpoint error (`numerical.composite-midpoint`) | pending · 5 statements | Finite ordered panel prefix with local Lipschitz bounds, actual interval-integral additivity, prefix integrability and sum of real midpoint panel error radii. **Outside this scope:** Automatic Lipschitz bounds, sharp constants, certified function oracle, adaptive refinement and executable reference/native correspondence. |
| Arbitrary finite capacity-balanced mixing (`numerical.finite-conservative-mixing`) | pending · 8 statements | Finite row-stochastic real update, order and maximum principle, capacity-weighted column conservation, sup error nonexpansion and finite-step invariance. **Outside this scope:** Constructing admissible updates from general physical meshes, CFL analysis for nonconstant steps, consistency, multidimensional PDE convergence. |
| Anchored graph Dirichlet uniqueness (`numerical.graph-dirichlet-uniqueness`) | pending · 5 statements | Undirected graph connectivity, linear graph Laplacian difference, positive edge-weight boundary-value uniqueness on components meeting the Dirichlet set and constant null solutions on components. **Outside this scope:** Existence, mesh-to-continuum consistency, coercivity estimates, nonzero Neumann boundaries, general PDE discretization and sparse solvers. |
| Integrated one-dimensional P1 finite-element stiffness (`numerical.p1-stiffness`) | pending · 8 statements | P1 affine shape functions, nodal values and affine reproduction, actual element derivative and real interval-integrated constant-coefficient stiffness, symmetry, nonnegative energy and constant nullspace.. **Outside this scope:** General element mappings, multidimensional or higher-order finite elements, assembly existence, boundary loads, variational convergence and mesh-to-continuum error.. |
| General finite-dimensional coercivity and residual certificate (`numerical.finite-residual-certificate`) | pending · 7 statements | Finite Euclidean inner-product Cauchy-Schwarz, squared norm zero iff zero, injectivity under supplied positive quadratic-form lower bound, exact residual action and squared a posteriori error bound for an existing solution.. **Outside this scope:** Existence and constructive solve, computation of coercivity or singular values, indefinite/rank-deficient conditioning, Krylov iteration and floating-point errors.. |
| Exact-real reciprocal and division enclosures (`numerical.interval-division`) | pending · 6 statements | Exact-real centre-radius separation from zero, reciprocal difference identity, sound reciprocal radius and product-based division for a denominator ball with positive separation.. **Outside this scope:** Validated input rejection wrapper, outward rounded machine arithmetic, transcendental enclosures and native interval implementation; no soundness claim when the denominator ball includes zero.. |
| Conservative arbitrary finite control-volume exchange (`numerical.closed-volume-flux`) | pending · 7 statements | Symmetric finite face conductances, exact cancellation of total exchange, capacity-weighted conservation for nonzero capacities, constant preservation, convex-form update and order/maximum principles under positive capacity and an explicit sufficient row CFL restriction.. **Outside this scope:** Geometric face quadrature, nonorthogonal diffusion, advective fluxes, boundaries/sources, temporal convergence and continuum consistency.. |
| Commuting Cartesian differences and discrete curl/divergence (`numerical.cartesian-difference-complex`) | pending · 7 statements | Scaled forward differences on the entire integer Cartesian lattice, mixed difference commutation, discrete curl of gradient and divergence of curl identities, constant and affine field consistency.. **Outside this scope:** Finite-domain boundary closures, staggered grids/DEC complexes, summation by parts, mesh-topology exactness, convergence and full electromagnetic time stepping.. |
| Integrated P1 stiffness assembly and anchored uniqueness (`numerical.p1-global-assembly`) | pending · 6 statements | Exact assembly of integrated local 1D affine element stiffness on arbitrary finite graph edges of positive length, weak action correspondence to weighted graph Laplacian, symmetry, nonnegative energy, edgewise nullspace and anchored boundary-value uniqueness.. **Outside this scope:** Multidimensional FEM bases, geometric mapping/Jacobians, mixed elements, existence, coercivity and mesh refinement error bounds.. |

## Axiom-family integration & spatial inference

| Item | Status | Scope / remaining obligations |
|---|---|---|
| AxiomAD differentiation and gradient correspondence (`bayes.ad`) | planned | Planned work item; no audited scope yet. |
| AxiomInfer HMC/NUTS/RMHMC, SMC and VI integration (`bayes.infer`) | planned | Planned work item; no audited scope yet. |
| Posterior, MAP, Laplace and model comparison (`bayes.posterior`) | planned | Planned work item; no audited scope yet. |
| AxiomGP spatial priors, kernels and kriging (`bayes.gp`) | planned | Planned work item; no audited scope yet. |
| Random fields, SPDEs and stochastic geology (`bayes.random`) | planned | Planned work item; no audited scope yet. |
| Filtering/smoothing and dynamic/ensemble inference (`bayes.filter`) | planned | Planned work item; no audited scope yet. |
| Transdimensional layers, objects and model uncertainty (`bayes.transdim`) | planned | Planned work item; no audited scope yet. |
| Hierarchical and joint calibration inference (`bayes.hier`) | planned | Planned work item; no audited scope yet. |
| Posterior predictive, resolution and uncertainty propagation (`bayes.uq`) | planned | Planned work item; no audited scope yet. |
| Surrogates, multifidelity and probabilistic numerics (`bayes.surrogate`) | planned | Planned work item; no audited scope yet. |
| Feature-based spatial prediction and conditional variance (`bayes.finite-spatial-prediction`) | pending · 10 statements | Finite feature covariance symmetry, unbiased constant prediction, explicit prediction-error variance, noise floor and scalar Schur-complement optimum/nonnegativity. **Outside this scope:** Measure-level GP conditioning, general matrix kriging, covariance kernels and hyperparameter inference, AxiomGP correspondence. |
| Finite-state Markov prediction and Bayesian update (`bayes.finite-state-filter`) | pending · 8 statements | Arbitrary finite previous/next state spaces, stochastic transition prediction preserves mass and nonnegativity, positive-evidence posterior normalization/support, uninformative updates and rank-one transition ambiguity. **Outside this scope:** Measure-level HMMs, smoothing, SMC/HMC, likelihood derivation, convergence and AxiomInfer interface correspondence. |
| Actual directional derivatives and finite observation adjoints (`bayes.directional-objective`) | pending · 6 statements | Actual HasDerivAt weighted residual derivative, finite sum derivative, linear observation-channel derivative and scalar composition chain rule; adjoint form of a transformed finite weighted squared objective along a differentiable parameter path.. **Outside this scope:** Full Frechet differentiability in arbitrary spaces, implicit/state-equation sensitivities, dimensional calculus and implementation correspondence to AxiomAD, native JVP/VJP or AD tapes.. |
| Finite hierarchical joint posterior and model evidence (`bayes.finite-hierarchical-evidence`) | pending · 8 statements | Finite model/state joint weights, nonnegative evidence and posterior masses for nonnegative inputs, model marginalization, normalization at nonzero total evidence, conditional factorization at nonzero model evidence and exclusion of zero prior/evidence model mass.. **Outside this scope:** Continuous and variable-dimensional measures, prior normalization policy, reversible-jump sampling, SMC evidence estimators, integration with actual AxiomInfer.. |

## GeoInverseDB, reference evidence & validation

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Analytical and independent synthetic fixtures (`validation.analytic`) | planned | Planned work item; no audited scope yet. |
| Worked textbook cases with provenance (`validation.textbook`) | planned | Planned work item; no audited scope yet. |
| Mandatory non-identifiable benchmark families (`validation.nonid`) | planned | Planned work item; no audited scope yet. |
| Calibration, noise, missing and adversarial datasets (`validation.noise`) | planned | Planned work item; no audited scope yet. |
| Field datasets, licenses, metadata and ground truth (`validation.field`) | planned | Planned work item; no audited scope yet. |
| Independent comparisons with existing solvers (`validation.cross`) | planned | Planned work item; no audited scope yet. |
| Simulation-based calibration and coverage (`validation.sbc`) | planned | Planned work item; no audited scope yet. |
| Scaling, memory and reproducible performance benchmarks (`validation.perf`) | planned | Planned work item; no audited scope yet. |
| Proof inventory, audit receipts and scope regression gates (`validation.audit`) | planned | Planned work item; no audited scope yet. |

## Native implementation & public interfaces

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Rust kernels and typed physical APIs (`native.rust`) | planned | Planned work item; no audited scope yet. |
| Reference/native correspondence (`native.refinement`) | planned | Planned work item; no audited scope yet. |
| IEEE floating-point and special-function bounds (`native.float`) | planned | Planned work item; no audited scope yet. |
| Parallel, streaming and deterministic reductions (`native.parallel`) | planned | Planned work item; no audited scope yet. |
| Sparse data/mesh operators and memory efficiency (`native.sparse`) | planned | Planned work item; no audited scope yet. |
| GPU kernels and correspondence (`native.gpu`) | planned | Planned work item; no audited scope yet. |
| Scientific formats, units and survey/mesh interchange (`native.io`) | planned | Planned work item; no audited scope yet. |
| Python APIs, NumPy/xarray and Pint interop (`native.python`) | planned | Planned work item; no audited scope yet. |
| Axiom-family versioning and stable interoperability (`native.interop`) | planned | Planned work item; no audited scope yet. |
| Packaging, documentation and examples (`native.packaging`) | planned | Planned work item; no audited scope yet. |

## AxiomGeo Studio & scientific exploration

| Item | Status | Scope / remaining obligations |
|---|---|---|
| Signal, spectral and dispersion exploration (`studio.signals`) | planned | Planned work item; no audited scope yet. |
| Maps, profiles, survey geometry and topography (`studio.maps`) | planned | Planned work item; no audited scope yet. |
| Linked sections, drillholes and 2D/3D models (`studio.sections`) | planned | Planned work item; no audited scope yet. |
| Uncertainty, residuals, sensitivity and resolution views (`studio.uncert`) | planned | Planned work item; no audited scope yet. |
| Interactive inversion, convergence and model editing (`studio.live`) | planned | Planned work item; no audited scope yet. |
| Survey design and time-lapse dashboards (`studio.design`) | planned | Planned work item; no audited scope yet. |
| Offline/interactive WebGPU/WASM and native backend (`studio.webgpu`) | planned | Planned work item; no audited scope yet. |
| Reproducible visual exports and reporting (`studio.export`) | planned | Planned work item; no audited scope yet. |
