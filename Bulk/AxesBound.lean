module

public import Bulk.AxesKernel

/-! # Bounding the response in an arbitrary direction by three axis responses -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Axes

open MeasureTheory Set
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Cut Bulk.Vector

def basis (i : Fin 3) : Space := WithLp.toLp 2 fun j => if j=i then 1 else 0

lemma basis_proj (i : Fin 3) (u : Fin n → Fin 3 → ℤ) :
    projected (basis i) u = ∑ j, (u j i : ℝ) := by
  simp [projected,basis,ite_mul]

lemma first (i : Fin 3) : change (swap 0 i) (basis i) = WithLp.toLp 2 ![1,0,0] := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [change,basis] <;> decide

lemma coord (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (i : Fin 3) :
    stiffness v L T n (basis i) = superfluidFraction (moved (swap 0 i) v) L T n := by
  rw [Dilate.first (legal _ hv) hL hT,← Axes.stiffness_eq (swap 0 i) v L T n (basis i),first]

lemma cauchy (z : Space) (u : Fin n → Fin 3 → ℤ) :
    projected z u ^ 2 ≤ ‖z‖^2 * ∑ i, projected (basis i) u ^ 2 := by
  simp only [basis_proj,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => z i) (fun i => ∑ j, (u j i : ℝ))

lemma moment_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    moment v L T n z ≤ ‖z‖^2 * ∑ i, moment v L T n (basis i) := by
  let f := fun i (g : Move n) => wt v L (1/T) g * projected (basis i) g.shift ^ 2
  have hf (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : Summable (f i) :=
    sum_finite hv hL hT n (basis i)
  have hs : Summable (fun g => ∑ i, f i g) := by
    simp only [Fin.sum_univ_three]
    exact ((hf 0 (Finset.mem_univ _)).add (hf 1 (Finset.mem_univ _))).add (hf 2 (Finset.mem_univ _))
  unfold moment
  rw [← Finset.mul_sum,mul_left_comm,← Summable.tsum_finsetSum hf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun g => ?_)
    (sum_finite hv hL hT n z) (hs.mul_left (‖z‖^2))
  dsimp only [f]
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cauchy _ _) (wt_pos hv _ (one_div_pos.mpr hT) _)

lemma evaluate (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : Space) :
    stiffness v L T n z =
      (L^2 / (2*n) * T / (partitionFunction v L T n 0).re) * moment v L T n z := by
  change L^2/(2*n) * iteratedDeriv 2 (response v L T n z) 0 = _
  rw [(smooth hv hL hT n z).2.2.2]
  ring

theorem control (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) {A : ℝ}
    (h : ∀ e, superfluidFraction (moved e v) L T n ≤ A) (z : Space) :
    stiffness v L T n z ≤ 3 * A * ‖z‖^2 := by
  have hp := Tag.partition_pos hv hL hT n
  have hm : stiffness v L T n z ≤ ‖z‖^2 * ∑ i, stiffness v L T n (basis i) := by
    simp_rw [evaluate hv hL hT]
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (moment_bound hv hL hT n z) (by positivity)
  refine hm.trans ?_
  rw [mul_comm _ (‖z‖^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [Fin.sum_univ_three,coord hv hL hT]
  linarith [h (swap 0 0),h (swap 0 1),h (swap 0 2)]

end Bulk.Axes
