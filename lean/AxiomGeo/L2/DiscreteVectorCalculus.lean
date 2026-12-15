import Mathlib

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.DiscreteVectorCalculus

/-- Forward coordinate differences on an unbounded Cartesian integer
lattice with prescribed scaling factors. Boundary closures and staggered
finite-domain layouts require separate incidence/trace contracts. -/
abbrev Field := ℤ → ℤ → ℤ → ℝ

def dx (sx : ℝ) (u : Field) : Field := fun i j k => sx*(u (i+1) j k-u i j k)
def dy (sy : ℝ) (u : Field) : Field := fun i j k => sy*(u i (j+1) k-u i j k)
def dz (sz : ℝ) (u : Field) : Field := fun i j k => sz*(u i j (k+1)-u i j k)

def curlX (sy sz : ℝ) (v w : Field) : Field := fun i j k => dy sy w i j k-dz sz v i j k
def curlY (sx sz : ℝ) (u w : Field) : Field := fun i j k => dz sz u i j k-dx sx w i j k
def curlZ (sx sy : ℝ) (u v : Field) : Field := fun i j k => dx sx v i j k-dy sy u i j k

def divergence (sx sy sz : ℝ) (u v w : Field) : Field := fun i j k => dx sx u i j k+dy sy v i j k+dz sz w i j k

theorem dx_dy_commute (sx sy : ℝ) (u : Field) : dx sx (dy sy u)=dy sy (dx sx u) := by
  funext i j k; unfold dx dy; ring

theorem dx_dz_commute (sx sz : ℝ) (u : Field) : dx sx (dz sz u)=dz sz (dx sx u) := by
  funext i j k; unfold dx dz; ring

theorem dy_dz_commute (sy sz : ℝ) (u : Field) : dy sy (dz sz u)=dz sz (dy sy u) := by
  funext i j k; unfold dy dz; ring

theorem curl_gradient_zero (sx sy sz : ℝ) (u : Field) :
    curlX sy sz (dy sy u) (dz sz u)=(fun _ _ _ => 0) ∧
    curlY sx sz (dx sx u) (dz sz u)=(fun _ _ _ => 0) ∧
    curlZ sx sy (dx sx u) (dy sy u)=(fun _ _ _ => 0) := by
  refine ⟨?_,?_,?_⟩
  · funext i j k; unfold curlX dy dz; ring
  · funext i j k; unfold curlY dx dz; ring
  · funext i j k; unfold curlZ dx dy; ring

theorem divergence_curl_zero (sx sy sz : ℝ) (u v w : Field) :
    divergence sx sy sz (curlX sy sz v w) (curlY sx sz u w) (curlZ sx sy u v)=(fun _ _ _ => 0) := by
  funext i j k; unfold divergence curlX curlY curlZ dx dy dz; ring

theorem constant_gradient_zero (sx sy sz a : ℝ) :
    dx sx (fun _ _ _ => a)=(fun _ _ _ => 0) ∧
    dy sy (fun _ _ _ => a)=(fun _ _ _ => 0) ∧
    dz sz (fun _ _ _ => a)=(fun _ _ _ => 0) := by simp [dx,dy,dz]

theorem affine_gradient (a b c d sx sy sz : ℝ) :
    dx sx (fun i j k => a*(i:ℝ)+b*(j:ℝ)+c*(k:ℝ)+d)=(fun _ _ _ => sx*a) ∧
    dy sy (fun i j k => a*(i:ℝ)+b*(j:ℝ)+c*(k:ℝ)+d)=(fun _ _ _ => sy*b) ∧
    dz sz (fun i j k => a*(i:ℝ)+b*(j:ℝ)+c*(k:ℝ)+d)=(fun _ _ _ => sz*c) := by
  refine ⟨?_,?_,?_⟩ <;> (funext i j k; simp only [dx,dy,dz]; push_cast; ring)

end AxiomGeo.DiscreteVectorCalculus
