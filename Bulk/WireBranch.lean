module

public import Bulk.WireAdjust
public import Bulk.WireAverage

/-! # One-step entropy inequality for the two settings of a switch -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Real (log)

def Entropy (P T : Finset ι) (u : Perm ι → ℝ) : Prop :=
  ∀ B, LocalTest P B → avg u (gap P T B (avg u (success P T))) ≤ 0

variable {P T : Finset ι} {u v : Perm ι → ℝ} {B : Perm ι → ι → ℝ} {m s : ℝ}

lemma avg_slack (hu : UnitLaw u) (P T : Finset ι) (a b : ι) :
    0 ≤ avg u (slack P T a b) ∧ avg u (slack P T a b) ≤ 2 * avg u (success P T) := by
  refine ⟨hu.nonneg fun π => (slack_bounds P T a b π).1,?_⟩
  rw [← avg_left]
  exact hu.mono fun π => (slack_bounds P T a b π).2

lemma Entropy.branch (he : Entropy P T u) (hu : UnitLaw u) (hB : LocalTest P B) (a b : ι)
    (hm : 0 < m) (hs : avg u (success P T) = s) (hd : avg u (slack P T a b) ≤ 2 * m) :
    avg u (gap P T B m) ≤ (s-m) * avg u (stay P B a b) -
      (2*m + avg u (slack P T a b)) * (s/m - 1) := by
  have h := avg_slack hu P T a b
  rw [hs] at h
  have ht := branch_tangent hm h.1 hd h.2
  rcases (show 0 ≤ s from hs ▸ hu.nonneg (success_nn P T)).eq_or_lt with hs0|hs0
  · subst s
    have hh : avg u (gap P T B m) ≤ avg u (fun π => -m * stay P B a b π) := by
      refine Finset.sum_le_sum fun π _ => ?_
      by_cases hw : u π = 0
      · simp [hw]
      rw [gap,hu.zero (success_nn _ _) hs0.symm hw,zero_mul,zero_sub]
      dsimp only
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_left (neg_le_neg
        (mul_le_mul_of_nonneg_left (hB.stay_le _ _ _) hm.le)) (hu.nn _)
    rw [avg_left] at hh
    rw [← hs0,zero_sub,zero_div,zero_sub]
    linarith [h.1]
  · have e : gap P T B m = fun π => gap P T (adjust P B a b m s) s π +
        (s-m) * stay P B a b π -
        (2 * success P T π + slack P T a b π) * (log s - log m) :=
      funext (hB.gap_adjust T a b hm hs0)
    have h0 := he _ (hB.adjust a b hm hs0)
    rw [hs] at h0
    rw [e,avg_sub,avg_add,avg_left,avg_right,avg_add,avg_left,hs]
    linarith

lemma UnitLaw.gap_zero (hu : UnitLaw u) (P T : Finset ι) (B : Perm ι → ι → ℝ)
    (hz : avg u (success P T) = 0) : avg u (gap P T B 0) = 0 := by
  refine Finset.sum_eq_zero fun π _ => ?_
  by_cases hw : u π = 0
  · simp [hw]
  simp [gap,hu.zero (success_nn _ _) hz hw]

theorem Entropy.half (he : Entropy P T u) (he' : Entropy P T v)
    (hu : UnitLaw u) (hv : UnitLaw v) (ht : T ⊆ P) (a b : ι)
    (h : ∀ F : Perm ι → ℝ, avg v F = avg u (fun π => F (swap a b * π))) :
    Entropy P T (Wire.half u v) := by
  intro B hB
  let m := avg (Wire.half u v) (success P T)
  rcases (show 0 ≤ m from (hu.half hv).nonneg (success_nn P T)).eq_or_lt with h0|h0
  · change avg _ (gap P T B m) ≤ 0
    rw [← h0,(hu.half hv).gap_zero _ _ _ h0.symm]
  have e : m = (avg u (success P T) + avg v (success P T)) / 2 := avg_half _ _ _
  have hs : avg v (slack P T a b) = avg u (slack P T a b) := by
    rw [h]; simp only [slack_swap ht]
  have ht' : avg v (stay P B a b) = avg u (stay P B a b) := by
    rw [h]; simp only [hB.stay_swap]
  have hd : avg u (slack P T a b) ≤ 2 * m := by
    linarith [(avg_slack hu P T a b).2,(avg_slack hv P T a b).2]
  have h1 := he.branch hu hB a b h0 rfl hd
  have h2 := he'.branch hv hB a b h0 rfl (hs.trans_le hd)
  rw [hs,ht'] at h2
  change avg _ (gap P T B m) ≤ 0
  rw [avg_half]
  have hsum := add_le_add h1 h2
  have hz : avg v (success P T) = 2*m - avg u (success P T) := by linarith
  rw [hz] at hsum
  have ht0 : (avg u (success P T) - m) * avg u (stay P B a b) -
        (2*m + avg u (slack P T a b)) * (avg u (success P T)/m - 1) +
        ((2*m - avg u (success P T) - m) * avg u (stay P B a b) -
        (2*m + avg u (slack P T a b)) * ((2*m-avg u (success P T))/m - 1)) = 0 := by
    field_simp; ring
  linarith only [hsum,ht0]

end Bulk.Wire
