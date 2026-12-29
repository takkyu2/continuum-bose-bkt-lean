module

public import Bulk.BaySlice

/-! # Both ends of the bridge have summable smoothed interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}

def charge (h : ℝ) (i : Fin j) := h / profile (spread (start h i) (finish h i))

lemma profile_mono : MonotoneOn profile (Set.Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  unfold profile
  gcongr

lemma charge_nonneg (hh : 0 < h) (i : Fin j) : 0 ≤ charge h i :=
  div_nonneg hh.le (profile_pos (spread_pos (start_pos hh i) (finish_pos hh i)).le).le

lemma charge_sum (hh : 0 < h) (j : ℕ) : ∑ i : Fin j, charge h i ≤ 8 := by
  let f (s : ℝ) := h / profile (s/2)
  have hp (s : ℝ) (hs : 0 < s) : 0 ≤ f s :=
    div_nonneg hh.le (profile_pos (by positivity)).le
  have hb : ∑ i : Fin j, f (start h i) ≤ 4 := by
    have he : ∀ i : Fin j, f (start h i) =
        2 * (h/2 / profile (((i.val+1:ℕ):ℝ)*(h/2))) := by
      intro i; unfold f start
      rw [Nat.cast_succ,mul_div_assoc]; ring
    simp_rw [he]
    rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i : ℕ => h/2 / profile (((i+1:ℕ):ℝ)*(h/2))) j]
    have hd := total_cost (show 0 < h/2 by positivity) j
    linarith [show 0 ≤ 2/√(1+(j:ℝ)*(h/2)) by positivity]
  have hr := Equiv.sum_comp Fin.revPerm (fun i : Fin j => f (start h i))
  simp only [Fin.revPerm_apply,start,Gap.rev_time] at hr
  have hd : ∑ i : Fin j, f (finish h i) ≤ 4 := hr.trans_le hb
  refine le_trans (sum_le_sum (s:=univ)
    (g:=fun i : Fin j => f (start h i) + f (finish h i)) (fun i _ => ?_))
      (by rw [sum_add_distrib];linarith)
  have ha := start_pos hh i
  have hb := finish_pos hh i
  refine le_trans (b:=f (min (start h i) (finish h i))) (div_le_div_of_nonneg_left hh.le
    (profile_pos (by positivity)) (profile_mono (by show 0 ≤ _; positivity)
    (spread_pos ha hb).le (spread_lower ha hb))) ?_
  rcases le_total (start h i) (finish h i) with hl|hl
  · rw [min_eq_left hl]; exact le_add_of_nonneg_right (hp _ hb)
  · rw [min_eq_right hl]; exact le_add_of_nonneg_left (hp _ ha)

end Bulk.Bay
