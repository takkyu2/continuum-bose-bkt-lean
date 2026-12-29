module

public import Bulk.RibbonCompact
public import Bulk.ThermalFinite

/-! # The small thermal density tail follows from the uniform exponential moment -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Half
open scoped ENNReal
open BoseGas2D.Gas (orbit)
variable {v : Space → ℝ≥0∞} {ε L T a b B : ℝ} {n : ℕ}

lemma hot_probe (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hb : 0 < b)
    (hh : tagMean v L T n (fun k => Real.exp (b*k)) ≤ B)
    (hn : B ≤ ε*(b*((n+1:ℕ):ℝ))) {f : ℝ → ℝ} (hf : Probe f) :
    tagMean v L T n (fun j => f (j/((n+1:ℕ):ℝ))) ≤ ε := by
  apply le_of_mul_le_mul_left _ (show 0 < b*((n+1:ℕ):ℝ) by positivity)
  rw [mul_comm _ ε]
  refine le_trans ?_ (hh.trans hn)
  unfold tagMean
  rw [← Tag.scale]
  refine Tag.mono hv hL hT fun π => ?_
  let k := (orbit π 0).card
  have hk : k ≤ n+1 := by simpa [k] using card_le_univ (orbit π 0)
  have hs := (hf.slope (x:=0) le_rfl (show 0 ≤ k/((n+1:ℕ):ℝ) by positivity)
    ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hk))).2
  rw [hf.zero,sub_zero,sub_zero] at hs
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b*((n+1:ℕ):ℝ))).trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith [Real.add_one_le_exp (b*k)]

lemma hot_window (he : 0 < ε) :
    Enclosed ε (Set.Iic (critical/2)) := by
  have hr := half_pos critical_pos
  obtain ⟨δ,C,c,B,b,hδ,_,_,hB,hb,h⟩ := Normal.finite hr (half_lt_self critical_pos)
  refine ⟨δ,max 1 (max (critical/2) (B/(ε*b))),hδ,le_max_left _ _,?_⟩
  intro v L T n hv hL hT hi hn hy f hf _
  have ht := Set.mem_Iic.mp hy
  obtain ⟨hu,hv'⟩ := max_le_iff.mp (max_le_iff.mp hn).2
  have hl := enough hr hL hT ht (K:=1) (by simpa using hu)
  have hd : Normal.size n L / thermal T ≤ critical/2 := by
    rw [Normal.thermal_eq hT,← Normal.scaled_size (Real.sqrt_pos.mpr hT) hL]
    exact ht
  have hz := (h v hv n L T hL hT hl hd hi).2.2
  refine (hot_probe hv hL hT hb hz ?_ hf).trans (le_add_of_nonneg_left
    (primitive_nonneg hf (escaped_unit (ratio_pos hL hT n))))
  rw [← mul_assoc]
  exact (div_le_iff₀' (mul_pos he hb)).mp hv'

end Bulk.Ribbon
