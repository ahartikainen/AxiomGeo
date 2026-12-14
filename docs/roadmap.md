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
