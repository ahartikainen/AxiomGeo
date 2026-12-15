import AxiomGeo.L2.FiniteResidualBounds

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AxiomGeo.DipoleCoupling
open FiniteResidualBounds
variable {I : Type} [Fintype I]

/-- Point magnetic dipole kernel evaluated along a prescribed unit separation
axis n, with transmitter moment m and receiver sensitivity axis s. This is
an ideal magnetostatic coupling, not the conductive secondary FDEM response
or a finite-coil model. -/
def field (k r : ℝ) (n m : I → ℝ) : I → ℝ :=
  fun i => (k/r^3)*(3*dot m n*n i-m i)

def coupling (k r : ℝ) (n m s : I → ℝ) : ℝ := dot s (field k r n m)

theorem coupling_formula (k r : ℝ) (n m s : I → ℝ) :
    coupling k r n m s=(k/r^3)*(3*dot m n*dot s n-dot s m) := by
  unfold coupling field
  -- Keep the dot products with n as scalar coefficients, and expand only
  -- the outer receiver sum.
  let c := dot m n
  change (∑ i, s i*((k/r^3)*(3*c*n i-m i)))=(k/r^3)*(3*c*(∑ i,s i*n i)-(∑ i,s i*m i))
  have h1 : (∑ i, (k/r^3)*(3*c*(s i*n i)))=(k/r^3)*(3*c*(∑ i,s i*n i)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
  have h2 : (∑ i, (k/r^3)*(s i*m i))=(k/r^3)*(∑ i,s i*m i) := by
    rw [Finset.mul_sum]
  calc
    (∑ i, s i*((k/r^3)*(3*c*n i-m i))) =
        (∑ i, (k/r^3)*(3*c*(s i*n i)))-(∑ i, (k/r^3)*(s i*m i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by rw [h1,h2]; ring

theorem reciprocal (k r : ℝ) (n m s : I → ℝ) : coupling k r n m s=coupling k r n s m := by
  rw [coupling_formula,coupling_formula,show dot s m=dot m s from FiniteOperators.inner_comm s m]
  ring

theorem reverse_axis (k r : ℝ) (n m s : I → ℝ) : coupling k r (fun i => -n i) m s=coupling k r n m s := by
  have hn (x : I → ℝ) : dot x (fun i => -n i)= -dot x n := by
    unfold dot FiniteOperators.inner
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [coupling_formula,coupling_formula,hn m,hn s]; ring

theorem axial (k r : ℝ) (n : I → ℝ) (h : normSq n=1) : coupling k r n n n=2*k/r^3 := by
  rw [coupling_formula]
  change (k/r^3)*(3*normSq n*normSq n-normSq n)=_
  rw [h]; ring

theorem transverse (k r : ℝ) (n m : I → ℝ) (h : normSq m=1) (ho : dot m n=0) : coupling k r n m m= -k/r^3 := by
  rw [coupling_formula,ho]
  change (k/r^3)*(3*0*0-normSq m)=_
  rw [h]; ring

theorem receiver_null (k r : ℝ) (n m s : I → ℝ) (h1 : dot s n=0) (h2 : dot s m=0) : coupling k r n m s=0 := by
  rw [coupling_formula,h1,h2]; ring

theorem inverse_cube (k r c : ℝ) (n m s : I → ℝ) (hc : c≠0) :
    coupling k (c*r) n m s=coupling k r n m s/c^3 := by
  rw [coupling_formula,coupling_formula,mul_pow]
  by_cases hr : r=0
  · simp [hr]
  · field_simp [hc,hr] <;> ring

end AxiomGeo.DipoleCoupling
