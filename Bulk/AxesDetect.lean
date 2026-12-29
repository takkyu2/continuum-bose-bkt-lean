module

public import Bulk.AxesBound

/-! # The probability of nonzero total winding controls every twist -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Axes

open MeasureTheory Set
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Cut Bulk.Vector

def nonzero (u : Fin n → Fin 3 → ℤ) : ℝ :=
  if ∃ i, ∑ j, u j i ≠ 0 then 1 else 0

lemma nonnegative (u : Fin n → Fin 3 → ℤ) : 0 ≤ nonzero u := by
  unfold nonzero
  split <;> simp

lemma at_most_one (u : Fin n → Fin 3 → ℤ) : nonzero u ≤ 1 := by
  unfold nonzero
  split <;> simp

lemma detect (u : Fin n → Fin 3 → ℤ) :
    nonzero u ≤ ∑ i, projected (basis i) u ^ 2 := by
  unfold nonzero
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => sq_nonneg (projected (basis k) u))
      (Finset.mem_univ i))
    rw [basis_proj, ← Int.cast_sum]
    generalize ∑ j, u j i = a at *
    rcases show a ≤ -1 ∨ 1 ≤ a by omega with ha|ha
    · have : (a:ℝ) ≤ -1 := by exact_mod_cast ha
      nlinarith
    · have : (1:ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma deficit (u : Fin n → Fin 3 → ℤ) (z : Space) (θ : ℝ) :
    1 - Real.cos (θ * projected z u) ≤ 2 * nonzero u := by
  unfold nonzero
  split
  · linarith [Real.neg_one_le_cos (θ * projected z u)]
  · rename_i h
    have hz (i : Fin 3) : ∑ j, (u j i : ℝ) = 0 := by
      have h' : ∑ j, u j i = 0 := by_contra fun hn => h ⟨i,hn⟩
      rw [← Int.cast_sum,h',Int.cast_zero]
    simp [projected,hz]

def part (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) :=
  (n.factorial:ℝ)⁻¹ * ∑' g : Move n, wt v L (1/T) g * nonzero g.shift

lemma part_sum (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Summable fun g : Move n => wt v L (1/T) g * nonzero g.shift :=
  Summable.of_nonneg_of_le (fun g => mul_nonneg (wt_pos hv _ (by positivity) g) (nonnegative _))
    (fun g => mul_le_of_le_one_right (wt_pos hv _ (by positivity) g) (at_most_one _))
    (wt_summable hv hL (by positivity) n)

lemma probability (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    boseMean v L T n (fun _ => nonzero) =
      part v L T n / (partitionFunction v L T n 0).re := by
  rw [part,sum_move (part_sum hv hL hT n),boseMean]
  have e (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
      wt v L (1/T) ⟨π,u⟩ * nonzero u = nonzero u * liftTrace v L T π u := mul_comm _ _
  simp only [e]

lemma part_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    part v L T n ≤ ∑ i, moment v L T n (basis i) := by
  let f := fun i (g : Move n) => wt v L (1/T) g * projected (basis i) g.shift ^ 2
  have hf (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : Summable (f i) :=
    sum_finite hv hL hT n (basis i)
  have hs : Summable (fun g => ∑ i, f i g) := by
    simp only [Fin.sum_univ_three]
    exact ((hf 0 (Finset.mem_univ _)).add (hf 1 (Finset.mem_univ _))).add (hf 2 (Finset.mem_univ _))
  unfold part moment
  rw [← Finset.mul_sum,← Summable.tsum_finsetSum hf]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun g => ?_)
    (part_sum hv hL hT n) hs) (by positivity)
  dsimp only [f]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (detect _) (wt_pos hv _ (one_div_pos.mpr hT) _)

end Bulk.Axes
