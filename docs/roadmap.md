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
