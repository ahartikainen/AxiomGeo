import AxiomGeo.L2.LinearIdentifiability

set_option autoImplicit false
open scoped BigOperators

namespace AxiomGeo.Convolution

/-- Finite input/output windows share index origin zero. Values outside the
input window are zero, not wrapped; the kernel is indexed by signed lag. -/
def lag {n m : ℕ} (i : Fin m) (j : Fin n) : ℤ := (i.val : ℤ)-(j.val : ℤ)

def window {K : Type} [Ring K] {n m : ℕ} (k : ℤ → K) (x : Fin n → K) (i : Fin m) : K :=
  ∑ j : Fin n, k (lag i j)*x j

def reflectedKernel {K : Type} (k : ℤ → K) (l : ℤ) : K := k (-l)

def deltaKernel {K : Type} [Ring K] (l : ℤ) : K := if l = 0 then 1 else 0

theorem lag_reverse {n m : ℕ} (i : Fin m) (j : Fin n) : lag i j = -lag j i := by
  unfold lag
  ring

theorem window_add {n m : ℕ} (k : ℤ → ℝ) (x z : Fin n → ℝ) :
    (window k (fun j => x j+z j) : Fin m → ℝ) = fun i => window k x i+window k z i := by
  funext i
  simp only [window, mul_add, Finset.sum_add_distrib]

theorem window_scale {n m : ℕ} (k : ℤ → ℝ) (x : Fin n → ℝ) (s : ℝ) :
    (window k (fun j => s*x j) : Fin m → ℝ) = fun i => s*window k x i := by
  funext i
  unfold window
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem window_zero {n m : ℕ} (k : ℤ → ℝ) :
    (window k (fun _ : Fin n => (0 : ℝ)) : Fin m → ℝ) = fun _ => 0 := by
  funext i
  simp [window]

theorem kernel_add {n m : ℕ} (k h : ℤ → ℝ) (x : Fin n → ℝ) :
    (window (fun l => k l+h l) x : Fin m → ℝ) = fun i => window k x i+window h x i := by
  funext i
  simp only [window, add_mul, Finset.sum_add_distrib]

theorem delta_identity {K : Type} [Ring K] {n : ℕ} (x : Fin n → K) :
    (window deltaKernel x : Fin n → K) = x := by
  funext i
  unfold window
  calc
    (∑ j : Fin n, deltaKernel (lag i j)*x j) = deltaKernel (lag i i)*x i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have hn : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        have hl : lag i j ≠ 0 := by
          unfold lag
          omega
        simp [deltaKernel, hl]
      · simp
    _ = x i := by simp [deltaKernel, lag]

/-- For causal kernels, input samples later than output i contribute zero. -/
theorem causal_term {n m : ℕ} (k : ℤ → ℝ) (x : Fin n → ℝ)
    (hk : ∀ l : ℤ, l < 0 → k l = 0) (i : Fin m) (j : Fin n) (h : i.val < j.val) :
    k (lag i j)*x j = 0 := by
  have hl : lag i j < 0 := by
    unfold lag
    omega
  rw [hk _ hl, zero_mul]

/-- The transpose of the rectangular zero-padded window is a convolution
with the reflected kernel and swapped input/output domains. -/
theorem window_adjoint {n m : ℕ} (k : ℤ → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ i : Fin m, window k x i*y i) = ∑ j : Fin n, x j*window (reflectedKernel k) y j := by
  calc
    (∑ i : Fin m, window k x i*y i) = ∑ i : Fin m, ∑ j : Fin n, (k (lag i j)*x j)*y i := by
      simp only [window, Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ i : Fin m, (k (lag i j)*x j)*y i := Finset.sum_comm
    _ = ∑ j : Fin n, x j*window (reflectedKernel k) y j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [window, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [reflectedKernel, ← lag_reverse i j]
      ring

theorem null_ambiguity {n m : ℕ} (k : ℤ → ℝ) (x v : Fin n → ℝ)
    (hv : (window k v : Fin m → ℝ) = fun _ => 0) :
    (window k (fun j => x j+v j) : Fin m → ℝ) = window k x := by
  rw [window_add, hv]
  funext i
  simp

noncomputable def squareNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

noncomputable def regularizedLoss {n m : ℕ} (k : ℤ → ℝ) (data : Fin m → ℝ)
    (p : Fin n → ℝ) (penalty : ℝ) (x : Fin n → ℝ) : ℝ :=
  squareNorm (fun i => window k x i-data i) + penalty*squareNorm (fun j => x j-p j)

theorem square_norm_nonnegative {n : ℕ} (x : Fin n → ℝ) : 0 ≤ squareNorm x := by
  unfold squareNorm
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem square_norm_coordinate {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    (x j)^2 ≤ squareNorm x := by
  unfold squareNorm
  exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)

theorem regularized_nonnegative {n m : ℕ} (k : ℤ → ℝ) (data : Fin m → ℝ)
    (p x : Fin n → ℝ) (penalty : ℝ) (hp : 0 ≤ penalty) : 0 ≤ regularizedLoss k data p penalty x := by
  unfold regularizedLoss
  exact add_nonneg (square_norm_nonnegative _) (mul_nonneg hp (square_norm_nonnegative _))

/-- A prior that already fits the observations has zero loss and is a global
minimizer. This is not a general regularized deconvolution solver. -/
theorem exact_prior_zero_loss {n m : ℕ} (k : ℤ → ℝ) (p : Fin n → ℝ) (penalty : ℝ) :
    regularizedLoss k (window k p : Fin m → ℝ) p penalty p = 0 := by
  simp [regularizedLoss, squareNorm]

theorem zero_loss_unique {n m : ℕ} (k : ℤ → ℝ) (data : Fin m → ℝ)
    (p x : Fin n → ℝ) (penalty : ℝ) (hp : 0 < penalty) (h : regularizedLoss k data p penalty x = 0) : x = p := by
  have hres := square_norm_nonnegative (fun i => window k x i-data i)
  have hprior := square_norm_nonnegative (fun j => x j-p j)
  unfold regularizedLoss at h
  have hz : squareNorm (fun j => x j-p j) = 0 := by
    by_contra hn
    have hpos := mul_pos hp (lt_of_le_of_ne hprior (Ne.symm hn))
    linarith only [h, hres, hpos]
  funext j
  have hj := square_norm_coordinate (fun j => x j-p j) j
  rw [hz] at hj
  change (x j-p j)^2 ≤ 0 at hj
  have hs : (x j-p j)^2 = 0 := le_antisymm hj (sq_nonneg _)
  have hm : (x j-p j)*(x j-p j) = 0 := by simpa only [pow_two] using hs
  rcases mul_eq_zero.mp hm with he | he <;> exact sub_eq_zero.mp he

end AxiomGeo.Convolution
