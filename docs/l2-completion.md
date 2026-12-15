# L2-first completion roadmap

The goal is scoped mathematical correctness for every applicable scientific
method and shared mathematical algorithm before new L3/L4 development. This
is not an assertion that the full library is L2. A broad method is not
finished merely because one restricted submodel is proved. Every future
scope must have explicit assumptions, a forward/algorithm contract, its
applicable correctness and failure/ambiguity obligations, independent
fixtures and a complete Lean kernel/axiom receipt. Use the existing L2/L3
campaign gate; retain the earlier L3 groups, but do not add new L3 work until
this mathematical backlog is resolved or the user changes priorities.

## Current campaign

Audit #11 (49556956137, commit `418585ec79ff8cf64142d48d7da1351d7c16f9ae`)
failed at three modules: `IntervalEnclosures` (absolute-value parser),
`ConservativeGraph` (unexpanded gradient in energy), and `DetectorResponse`
(equality orientation and denominator cancellation). The previously failing
Cramer proof and 15 of the 18 new L2 groups compiled. The full axiom audit
was skipped; successful module builds do not promote any group.

Campaign 017 repairs these three modules without changing the existing theorem
statements. It adds 69 L2 candidates in ten scoped groups:

| Group | Statements | Remaining broad obligation |
|---|---:|---|
| ObservationComposition | 6 | Nonlinear and time-varying survey operators, uncertain geometry and clocks |
| CovariancePropagation | 6 | Probability-measure derivation, general correlated likelihood |
| BoxConstraints | 8 | Coupled NNLS and constrained nonlinear inversion |
| CompositeMidpoint | 5 | Certified oracle and adaptive error control |
| RayTomography | 6 | Eikonal solution, changing paths and practical inverse resolution |
| MTImpedance | 7 | Conductive vector Maxwell derivation and layered/tensor MT |
| PlanarGravity | 9 | Finite bodies and distributional source/boundary theory |
| BackwardEM | 8 | Full vector Maxwell PDE, dispersive media and general boundaries |
| ConservativeExchange | 8 | Multidimensional conservative transport and continuum convergence |
| DecayChain | 6 | Equal-rate and branching chains, positivity and daughter uniqueness |

The inventory is now 585 statements: 526 L2 and 59 existing L3. The last
successful audit (#9) remains 319 (284 L2, 35 L3). There are 242 pending L2
statements and 24 pending earlier L3 statements; none has been promoted. The
230 roadmap items comprise 22 historically audited groups, 35 pending groups
and 173 broad planned/ungraded items. Counts do not measure percentage of
completion. All original broad items below remain visible; restricted proofs
cannot discharge their broader scope by themselves.

## Remaining full-library obligations

Every entry below is still broad and ungraded. The descriptions in each
section define the direction of the next scoped mathematical contracts;
they do not confer L2 on the listed tasks. Split as needed, and retain every
original parent item until its full scientific scope is accounted for.
The final three sections contain delivery and evidence work, which needs
appropriate tests and later refinement evidence rather than forced L2 labels.

### Quantities, geometry & data (7 broad items)

Typed rational dimensions and dimensional calculus, general coordinate/CRS and trajectory transforms with domains and inverse properties, observation/mask operators and synchronized clocks.

- `foundations.rational-units`: Rational powers and logarithmic units
- `foundations.dim-calculus`: Dimensioned differentiation, integration and Jacobians
- `foundations.crs`: Geodetic CRS, map projections and general rotations
- `foundations.terrain`: Terrain, borehole trajectories and irregular geometry
- `foundations.data`: Typed observations, masks, covariance and provenance
- `foundations.survey-ops`: General source/receiver observation operators
- `foundations.time`: Time synchronization, coordinate and clock uncertainty

### Calibration & measurement (6 broad items)

Instrument response, saturation, transfer-function and timing/orientation corrections under explicit domains; identifiability and propagation of joint calibration errors.

- `calibration.nonlinear`: Nonlinear response and saturation
- `calibration.drift`: Drift, temperature and time-dependent calibration
- `calibration.transfer`: Instrument transfer functions, bandwidth and sampling
- `calibration.timing`: Time-zero, triggering and sensor latency
- `calibration.orientation`: Sensor position, tilt, orientation and calibration
- `calibration.joint`: Joint/hierarchical calibration uncertainty

### Probability, noise & uncertainty (7 broad items)

Proper normalized laws (continuous and discrete), moments, covariance/complex data likelihoods, explicit missing/censored models and calibrated predictive observables.

- `probability.gauss`: Normalized Gaussian models and moments
- `probability.poisson`: Poisson variance, measures and independent counting
- `probability.cov`: Full correlated likelihood and covariance matrices
- `probability.robust`: Robust, censored, missing and outlier observations
- `probability.complex`: Complex waveform and spectral likelihoods
- `probability.uncertain`: Uncertain forward inputs and model discrepancy
- `probability.diagnostics`: Calibration, predictive checks and uncertainty validation

### Inverse problems & identifiability (12 broad items)

General existence/uniqueness or explicit non-identifiability, objective and constraint semantics, derivatives, regularization, optimizer conditions, resolution and multiphysics/time-lapse consistency.

- `inverse.rank`: Numerical rank, SVD, resolution and approximate identifiability
- `inverse.constraints`: Constrained inversion, bounds and NNLS
- `inverse.regularize`: Smoothness, sparsity, TV and structural regularization
- `inverse.nonlinear`: Gauss-Newton, LM and trust-region methods
- `inverse.opt`: Gradient, quasi-Newton and proximal optimization
- `inverse.initial`: Initialization, multistart and coarse-to-fine solves
- `inverse.partial`: Partial identification, stability and uncertainty sets
- `inverse.objects`: Layer/object/shape, topology and transdimensional inversion
- `inverse.fingerprints`: Fingerprint detection and matched model families
- `inverse.design`: Sensitivity, optimal survey design and active learning
- `inverse.joint-inverse`: Joint and coupled multiphysics inversion
- `inverse.time-lapse`: Time-lapse and dynamic inversion

### Field equations & material physics (11 broad items)

Differential identities and distributions, constitutive laws with dimensions/domains, continuum source/boundary solutions, layer transfer and energy/dissipation/positivity guarantees.

- `fields.vector`: Vector/tensor differential operators and integral identities
- `fields.pde`: General Laplace/Poisson boundary and source problems
- `fields.green`: Green functions, fundamental solutions and distributions
- `fields.conserve`: Continuum conservation and constitutive laws
- `fields.layered`: Layered-earth continuity and transfer matrices
- `fields.elastic`: Elasticity, stress, strain and wave constitutive laws
- `fields.porous`: Porosity, saturation and rock-physics mixing laws
- `fields.archie`: Archie/Waxman-Smits and electrical petrophysics
- `fields.em-mix`: Permittivity mixing, dispersion and effective media
- `fields.moduli`: Elastic bounds, Gassmann and fluid substitution
- `fields.anisotropy`: Anisotropic and heterogeneous materials

### DC resistivity & induced polarization (9 broad items)

Layered surface DC/IP and multidimensional electrode forward models, complex dispersion, electrokinetic sources and time-lapse response; reciprocal/limit cases and identifiability.

- `electrical.dc-layers`: 1D VES and layered DC forward/inverse
- `electrical.ert2`: 2D/2.5D ERT and topography
- `electrical.ert3`: 3D ERT, irregular and borehole surveys
- `electrical.dc-anis`: Anisotropic DC and complex geometries
- `electrical.ip-time`: Time-domain induced polarization
- `electrical.ip-spec`: Spectral IP, complex resistivity and Cole-Cole/Debye
- `electrical.sp`: Self-potential and electrokinetic sources
- `electrical.dc-special`: Mise-a-la-masse and capacitive resistivity
- `electrical.dc-tl`: Electrical time-lapse and monitoring

### Gravity & gravity gradiometry (6 broad items)

Analytical and distributed density kernels, gradients, terrain/coordinate corrections and continuation; inverse ambiguities and singular-source assumptions.

- `gravity.analytic`: Slabs, cylinders, prisms, polygons and ellipsoids
- `gravity.density`: Spatially varying density and tesseroids
- `gravity.gradient`: Gravity vector, tensors and gradiometry
- `gravity.correct`: Tides, drift, latitude, elevation and terrain corrections
- `gravity.continue`: Continuation, regional/residual and equivalent sources
- `gravity.invert`: 2D/3D density, depth, shape and cavity inversion

### Magnetics (6 broad items)

Vector dipole derivation, distributed magnetization, susceptibility/remanence, demagnetization and orientation corrections; vector/tensor inversion and ambiguity.

- `magnetics.vector`: Full vector dipole, arbitrary orientations and gradients
- `magnetics.bodies`: Prisms, spheres and distributed magnetization
- `magnetics.induced`: Induced and remanent magnetization, demagnetization
- `magnetics.hyst`: Susceptibility, hysteresis, viscosity and frequency
- `magnetics.correct`: Diurnal/background, orientation and platform corrections
- `magnetics.invert`: TMI, vector/tensor and 3D magnetic inversion

### Seismic & elastic waves (11 broad items)

Multilayer ray and wave equations, picking model, reflection/mode conversion, imaging and surface-wave dispersion, borehole geometry and coupled physics; admissibility and inverse limits.

- `seismic.multi`: Multilayer, dipping and anisotropic first arrivals
- `seismic.pick`: Probabilistic first-arrival and phase picking
- `seismic.tomography`: Ray/eikonal travel-time tomography
- `seismic.reflection`: Reflection, transmission, AVO and mode conversion
- `seismic.imaging`: NMO, stacking, migration and diffraction imaging
- `seismic.wave`: Acoustic/elastic wave propagation and attenuation
- `seismic.fwi`: Full waveform inversion and source estimation
- `seismic.surface`: Rayleigh/Love dispersion, MASW/SASW/ReMi
- `seismic.ambient`: Ambient noise, SPAC and HVSR
- `seismic.borehole`: Downhole, crosshole, VSP and DAS
- `seismic.coupled`: Seismoelectric and coupled-wave methods

### GPR & electromagnetic methods (12 broad items)

Vector Maxwell and lossy/dispersive solutions, layered and finite-offset GPR, antenna/direct-wave response, FDEM/TEM/MT/VLF and 3D geometry; calibration and coupled inverse identifiability.

- `em.maxwell`: Full vector Maxwell equations, sources and boundaries
- `em.lossy`: Conductive and dispersive wave propagation
- `em.gpr-offset`: GPR finite-offset hyperbolas, CMP and layers
- `em.gpr-antenna`: Antenna coupling, direct/air wave and time-zero removal
- `em.gpr-image`: GPR migration, deconvolution and permittivity imaging
- `em.fdem`: FDEM / Slingram low-induction and full models
- `em.fdem-geometry`: FDEM height, tilt, phase and coil geometries
- `em.tem`: TEM layered earth, loops and arbitrary waveforms
- `em.em3`: 2D/3D EM, airborne and borehole models
- `em.mt`: MT/AMT, impedance and apparent resistivity
- `em.vlf`: VLF, RMT, CSAMT and controlled-source EM
- `em.em-joint`: Joint conductivity, susceptibility and permittivity inversion

### Radiometrics & particle methods (8 broad items)

Decay chains, transport, realistic detector response, spectra/unmixing, equilibrium assumptions, height/attenuation corrections, neutron and muon response and inversion.

- `radiometry.chains`: Decay chains, equilibrium and abundance/activity
- `radiometry.transport`: Photon transport, scattering and attenuation buildup
- `radiometry.detector`: Energy calibration, resolution, efficiency and dead time
- `radiometry.spectra`: Gamma spectra, peak fitting and K/eU/eTh unmixing
- `radiometry.airborne`: Airborne height, terrain, water/snow and radon corrections
- `radiometry.spectral-inverse`: Full-spectrum inversion and spatial radiometric surveys
- `radiometry.nuclear`: Gamma-gamma, neutron, activation and cosmic-neutron methods
- `radiometry.muon`: Muon transmission and density imaging

### NMR, hydrology, thermal & geotechnical (12 broad items)

Vector Bloch, groundwater/tracer/thermal transport, geotechnical stress/poroelasticity, borehole and geodesy operators, acoustic and remote sensing; stated PDE and measurement assumptions.

- `other.nmr`: Surface/borehole NMR, Bloch and relaxation
- `other.nmr-inv`: NMR coil sensitivity and multiexponential inversion
- `other.hydro`: Darcy flow, Richards equation and hydraulic properties
- `other.tracer`: Advection, diffusion, tracers and reactive transport
- `other.thermal`: Heat conduction, advection, temperature and geothermal
- `other.freeze`: Freeze-thaw, thermal monitoring and borehole/DTS
- `other.geotech`: Geomechanics, rock stress, poroelasticity and consolidation
- `other.slope`: Slope/fracture and coupled THMC models
- `other.borehole`: Borehole logs, geometry, fluid and formation properties
- `other.geodesy`: GNSS, InSAR, LiDAR, tilt and strain
- `other.acoustic`: Acoustic, ultrasonic, sonar and related sensing
- `other.remote`: Optical, hyperspectral and microwave observations

### Signals, transforms & deconvolution (12 broad items)

Exact transforms and adjoints, Parseval and convolution, sampling/aliasing and filters, stable interpolation, deconvolution uniqueness/ambiguity, low-rank and nonlinear feature operators.

- `signals.conv`: Discrete convolution, adjoint and boundary conventions
- `signals.dft`: DFT/FFT normalization, inverse and Parseval
- `signals.nonuniform`: NUFFT, Lomb-Scargle and irregular sampling
- `signals.tf`: STFT, wavelets and time-frequency analysis
- `signals.filter`: FIR/IIR, dewow, filters and stable transfer functions
- `signals.corr`: Correlation, matched filters and delay estimation
- `signals.resample`: Interpolation, resampling, anti-aliasing and gaps
- `signals.deconv`: Wiener, Tikhonov, sparse and blind deconvolution
- `signals.svd`: PCA/SVD, low-rank and background removal
- `signals.picking`: Peak, edge, change-point and waveform detection
- `signals.fk`: Frequency-wavenumber and polarization analysis
- `signals.provenance`: Reproducible processing graph and raw-data provenance

### Numerical algorithms & certified solvers (17 broad items)

Interval/transcendental enclosures, composite integration, general linear algebra and residuals, meshes/discrete differential operators, consistent PDE discretization, stability/convergence, adjoint correctness.

- `numerical.interval`: Interval arithmetic and transcendental enclosures
- `numerical.quad`: Certified numerical quadrature and integration error
- `numerical.special`: Bessel, Hankel, Legendre and special functions
- `numerical.linear`: General dense/sparse linear system solvers
- `numerical.residual`: Residual, conditioning and a posteriori error bounds
- `numerical.krylov`: Matrix-free CG, GMRES, MINRES and preconditioning
- `numerical.grid`: Grids, meshes, interpolation and boundary conditions
- `numerical.diff`: Discrete gradients, divergence, curl and conservation
- `numerical.fd`: Finite differences and FDTD
- `numerical.fv`: Finite volume methods and conservative fluxes
- `numerical.fem`: Finite elements and variational discretization
- `numerical.bem`: Boundary elements and integral operators
- `numerical.ode`: ODE time integration and stability
- `numerical.pde`: PDE stability, consistency and convergence
- `numerical.adaptive`: Adaptive discretization and multigrid
- `numerical.adjoint`: Discrete adjoints, sensitivities and implicit differentiation
- `numerical.errors`: Reference/native numerical error composition

### Axiom-family integration & spatial inference (10 broad items)

Correct mathematical interface contracts for differentiated objectives, inference and spatial priors; proper posterior/uncertainty definitions, dynamics and surrogates, with Axiom dependency evidence.

- `bayes.ad`: AxiomAD differentiation and gradient correspondence
- `bayes.infer`: AxiomInfer HMC/NUTS/RMHMC, SMC and VI integration
- `bayes.posterior`: Posterior, MAP, Laplace and model comparison
- `bayes.gp`: AxiomGP spatial priors, kernels and kriging
- `bayes.random`: Random fields, SPDEs and stochastic geology
- `bayes.filter`: Filtering/smoothing and dynamic/ensemble inference
- `bayes.transdim`: Transdimensional layers, objects and model uncertainty
- `bayes.hier`: Hierarchical and joint calibration inference
- `bayes.uq`: Posterior predictive, resolution and uncertainty propagation
- `bayes.surrogate`: Surrogates, multifidelity and probabilistic numerics

### GeoInverseDB, reference evidence & validation (9 broad items)

Independent fixtures, provenance, non-identifiability and adversarial cases, comparison and reproducibility. These are acceptance/evidence tasks, not automatically L2 mathematical theorems.

- `validation.analytic`: Analytical and independent synthetic fixtures
- `validation.textbook`: Worked textbook cases with provenance
- `validation.nonid`: Mandatory non-identifiable benchmark families
- `validation.noise`: Calibration, noise, missing and adversarial datasets
- `validation.field`: Field datasets, licenses, metadata and ground truth
- `validation.cross`: Independent comparisons with existing solvers
- `validation.sbc`: Simulation-based calibration and coverage
- `validation.perf`: Scaling, memory and reproducible performance benchmarks
- `validation.audit`: Proof inventory, audit receipts and scope regression gates

### Native implementation & public interfaces (10 broad items)

Native API contracts and reference correspondence, floating-point, parallel/GPU, packaging and interoperation. Defer native promotion until applicable mathematical correctness and later implementation evidence.

- `native.rust`: Rust kernels and typed physical APIs
- `native.refinement`: Reference/native correspondence
- `native.float`: IEEE floating-point and special-function bounds
- `native.parallel`: Parallel, streaming and deterministic reductions
- `native.sparse`: Sparse data/mesh operators and memory efficiency
- `native.gpu`: GPU kernels and correspondence
- `native.io`: Scientific formats, units and survey/mesh interchange
- `native.python`: Python APIs, NumPy/xarray and Pint interop
- `native.interop`: Axiom-family versioning and stable interoperability
- `native.packaging`: Packaging, documentation and examples

### AxiomGeo Studio & scientific exploration (8 broad items)

Scientific display/data linkage, units, selection, uncertainty and reproducible export semantics. UI usability and interaction tests are separate from mathematical proof levels.

- `studio.signals`: Signal, spectral and dispersion exploration
- `studio.maps`: Maps, profiles, survey geometry and topography
- `studio.sections`: Linked sections, drillholes and 2D/3D models
- `studio.uncert`: Uncertainty, residuals, sensitivity and resolution views
- `studio.live`: Interactive inversion, convergence and model editing
- `studio.design`: Survey design and time-lapse dashboards
- `studio.webgpu`: Offline/interactive WebGPU/WASM and native backend
- `studio.export`: Reproducible visual exports and reporting

## Execution sequence

1. Fix and audit this batch. Do not advance the historical progress snapshot
   until the real matching evidence passes. The existing CI remains one
   consolidated gate and one evidence ZIP.
2. Complete shared L2 dimensions, geometry, probability, general inverse
   objectives/constraints, numerical linear operators, intervals, integration,
   Fourier and discrete conservation/adjoints. Prefer reusable mathematical
   models and explicit failure/ambiguity theorems over method-specific copies.
3. Derive and check continuum and discrete physical forward models for all
   method families, including physical boundary/interface conditions and
   their limiting/degenerate cases. For material laws, separate assumed
   empirical domain from mathematical consequences.
4. Check method-specific inverse problems, non-identifiability witnesses,
   joint/time-lapse models and Axiom-family mathematical contracts. Track
   any missing assumptions, native implementations and validation sources.
5. Only after the agreed applicable L2 scope passes, resume L3 executable
   references and finite-iteration error guarantees, then Rust/native L4.
   Do not claim arbitrary continuum physics or field-data validity from a
   finite mathematical fixture. Validation, native APIs and Studio remain
   separately tracked in the full inventory.

See the [live proof inventory](progress/progress.md) for audited scopes,
pending groups and exclusions. Scientific provenance remains in `research/`.
