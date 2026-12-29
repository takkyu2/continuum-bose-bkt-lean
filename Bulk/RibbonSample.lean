module

public import Bulk.RibbonClasses

/-! # Replacing all labels by the eligible ones in a sample of fixed size -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Wire Half
open BoseGas2D.Gas (orbit)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Finset ι}
  (π : Perm ι) (k : ℕ) {f : ℝ → ℝ}

lemma projected (hP : 0 < P.card) (hf : Probe f)
    (hc : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t))
    {C : Finset ι} (hC : C ∈ classes π) :
    rate C * f (rate C) ≤
      avg law (fun σ =>
        let t := share C (active π (draw P σ) k) P.card
        t * f t) + (2*k*rate P + k/(Fintype.card ι:ℝ)) * rate C := by
  let t (σ : Perm ι) := share C (active π (draw P σ) k) P.card
  have ht (σ) : t σ ∈ Set.Icc (0:ℝ) 1 := share_unit hP (active_card P π k σ)
  have hr := rate_nn P
  have hu := rate_nn C
  have hv := rate_le C
  have h₁ : 0 ≤ avg law (fun σ => t σ * f (t σ)) := unit.nonneg fun σ =>
    mul_nonneg (ht σ).1 (hf.nonnegative (ht σ).1 (ht σ).2)
  rcases lt_or_ge k C.card with h|h
  · have hq (i : ι) (hi : i ∈ C) : k < (orbit π i).card := by
      rw [inside_class π hC hi]; exact h
    have he := share_bound P π k hP C (fun i hi => hq i hi)
    have hm : avg law t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨unit.nonneg fun σ => (ht σ).1,unit.bound fun σ => (ht σ).2⟩
    have h₂ := hc.map_sum_le (t:=univ) (w:=law) (p:=t) (fun _ _ => unit.nn _)
      unit.prob (fun σ _ => ht σ)
    simp only [smul_eq_mul] at h₂
    change avg law t * f (avg law t) ≤ avg law (fun σ => t σ * f (t σ)) at h₂
    change rate C - k * rate P * rate C ≤ avg law t at he
    have hg := slope_bound hf (show rate C ∈ Set.Icc (0:ℝ) 1 from ⟨hu,hv⟩)
      hm (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hr) hu) (by linarith)
    change _ ≤ avg law (fun σ => t σ * f (t σ)) + _
    linarith [mul_nonneg (show 0 ≤ (k:ℝ)/Fintype.card ι by positivity) hu]
  have he := (hf.slope (x:=0) le_rfl hu hv).2
  rw [hf.zero] at he
  have hs : rate C ≤ (k:ℝ)/Fintype.card ι :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  change _ ≤ avg law (fun σ => t σ * f (t σ)) + _
  rw [mul_comm (rate C) (f _)]
  exact (mul_le_mul_of_nonneg_right (show f (rate C) ≤ 2*k*rate P + (k:ℝ)/Fintype.card ι from
    (le_trans (by linarith : f (rate C) ≤ (k:ℝ)/Fintype.card ι) (le_add_of_nonneg_left
      (by positivity)))) hu).trans (le_add_of_nonneg_left h₁)

lemma sample [Nonempty ι] (hP : 0 < P.card) (hf : Probe f)
    (hc : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    (∑ i, f (rate (orbit π i))) / Fintype.card ι ≤
      avg law (fun σ => panel f π (active π (draw P σ) k) P.card / P.card) +
      (2*k*rate P + k/(Fintype.card ι:ℝ)) := by
  rw [full_sum]
  simp only [panel_sum]
  have h := sum_le_sum (s:=classes π) fun _ hi => projected π k hP hf hc hi
  rw [sum_add_distrib,← mul_sum,rate_sum,mul_one] at h
  simpa only [avg_sum law (classes π) (fun C σ =>
    share C (active π (draw P σ) k) P.card * f (share C (active π (draw P σ) k) P.card))] using h

end Bulk.Ribbon
