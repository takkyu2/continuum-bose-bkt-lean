module

public import Bulk.RibbonProjection
public import Bulk.RibbonTransfer
public import Bulk.EmpiricalVector

/-! # Remove the empirical mass of short cycles before the spatial estimate -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Filter Topology Fugacity Empirical
open BoseGas2D.Gas (orbit)
open scoped ENNReal
variable {x z ε : ℝ} {n B : ℕ}

def escapedPart (x : ℝ) := 1 - min x critical/x

lemma escaped_unit (hx : 0 < x) : escapedPart x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((div_le_one hx).mpr (min_le_left _ _)),
    sub_le_self _ (div_nonneg (le_min hx.le critical_pos.le) hx.le)⟩

lemma long_count (π : Perm (Fin (n+1))) (B : ℕ) :
    rate (long π B) = 1 - ∑ i ∈ range B, Empirical.count (i+1) π / ((n+1:ℕ):ℝ) := by
  have ht (a : Fin (n+1)) :
      ∑ i ∈ range B, (if (orbit π a).card = i+1 then (1:ℝ) else 0) =
        if (orbit π a).card ≤ B then 1 else 0 := by
    have hp := BoseGas2D.Gas.Tag.size π a
    set m := (orbit π a).card
    by_cases h : m ≤ B
    · rw [sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega))]
      · simp [Nat.sub_add_cancel (show 1 ≤ m by omega),h]
      exact fun i _ hi => ite_eq_right (by omega)
    rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
  have hh : ((long π B).card:ℝ) +
      (∑ i ∈ range B, Empirical.count (i+1) π) = ((n+1:ℕ):ℝ) := by
    unfold Empirical.count
    rw [sum_comm]
    have hl : ((long π B).card:ℝ) =
        ∑ a, if B < (orbit π a).card then (1:ℝ) else 0 := by simp [long]
    rw [hl,← sum_add_distrib]
    have he (a : Fin (n+1)) :
        (if B < (orbit π a).card then (1:ℝ) else 0) +
          (if (orbit π a).card ≤ B then 1 else 0) = 1 := by
      split_ifs <;> first | (solve | norm_num) | omega
    simp only [ht,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [rate,Fintype.card_fin,eq_sub_iff_add_eq,← sum_div,← add_div,hh,div_self (by positivity)]

lemma extra_small (hx : 0 < x) (hε : 0 < ε)
    (hb : 1 - ∑ i ∈ range B, Fugacity.law x z i < escapedPart x + ε)
    (π : Perm (Fin (n+1))) :
    extraMass π B (escapedPart x) ≤
      2*ε + (if ε ≤ Empirical.spectrum x z B n π then (1:ℝ) else 0) := by
  have he : 0 ≤ escapedPart x := (escaped_unit hx).1
  unfold extraMass
  split
  · exact max_le (by positivity) (by linarith [rate_le (long π B)])
  rename_i h
  apply max_le (by positivity)
  have hs := sum_le_sum (s:=range B) (fun i _ =>
    neg_le_abs (Empirical.count (i+1) π / ((n+1:ℕ):ℝ) - Fugacity.law x z i))
  rw [sum_neg_distrib,sum_sub_distrib] at hs
  unfold Empirical.spectrum delta at h
  rw [long_count]
  linarith

lemma population (hx : 0 < x) :
    Tendsto (fun p : Trial => ((p.n+1:ℕ):ℝ)) (near x) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨j,hj⟩ := exists_nat_gt b
  filter_upwards [many hx j] with p hp
  exact hj.le.trans (Nat.cast_le.mpr (by omega))

lemma short_excess (hx : 0 < x) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ p in near x,
      expect p.v p.L (n:=p.n+1) (fun π => extraMass π B (escapedPart x)) ≤ 3*ε := by
  obtain ⟨z,hz,h1,he⟩ := solve hx
  obtain ⟨B,hB⟩ := ((escaped hx hz h1 he).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  obtain ⟨c,hc,ht⟩ := rare hx (vector hx hz h1 he B) hε
  refine ⟨B,?_⟩
  have hd := (population hx).const_mul_atTop hc
  filter_upwards [legal,ht,hd.eventually (eventually_ge_atTop (-Real.log ε))] with p hp hh hq
  have h := Tag.mono hp.1 (one_pos.trans_le hp.2) one_pos (n:=p.n+1) (extra_small hx hε hB)
  rw [Tag.add,Tag.mean_const hp.1 (one_pos.trans_le hp.2) one_pos] at h
  have hw : Real.exp (-c*((p.n+1:ℕ):ℝ)) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε]
    linarith
  exact h.trans ((add_le_add le_rfl (hh.trans hw)).trans_eq (by ring))

end Bulk.Ribbon
