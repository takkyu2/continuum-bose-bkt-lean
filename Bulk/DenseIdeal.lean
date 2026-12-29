module

public import Bulk.DenseScale
public import Bulk.Fugacity
public import Bulk.LocalCounter

/-! # Keeping the kinetic term in the canonical trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

open Removal

variable [ThermalWindow]

lemma box_one {p : ℝ} {s : ℕ} (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (hh : BoxCost v L m 1 s p n) :
    ENNReal.ofReal (fieldTrace v L T m n 0) ≤
      ENNReal.ofReal (Real.exp (-(1/T * (p * (n-(s:ℝ)^2))))) *
        boseRegion L n Set.univ 0 (1/T/2) := by
  have ht := one_div_pos.mpr hT
  have hE := isPotential_energy hv L m n
  rw [Insertion.fieldTrace_zero,ofReal_boseTrace hL hE ht]
  refine boseRegion_le_mul (Real.exp_pos _).le (fun f hf => peierlsTerm_le ht ?_)
  have hn := isNice_of_isTrial hf
  have h₁ := hh Finset.univ Set.univ (fun x _ => Finset.mem_univ _) f hf
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,one_pow,Nat.cast_one,
    one_mul] at h₁
  have h₂ := formEnergy_zero_le hv hL m hn
  linarith only [h₁,h₂]

lemma entropy {b : ℝ} (hb : 0 < b) (ht : IsLow ρ T) (hL : 1 ≤ L)
    (hρ : (1+1/b)*12*energyUnit ≤ b*ρ) (hn : (n:ℝ) ≤ 2*ρ*L^3) :
    boseRegion L n Set.univ 0 (1/T/2) ≤ ENNReal.ofReal (Real.exp (3*b*(ρ*L^3))) := by
  have hL0 := one_pos.trans_le hL
  have hT := ht.1
  have hu := energyUnit_ge
  have hp : heatPrice (1/T/2) L ≤ 3*energyUnit :=
    (heatPrice_le (u := energyUnit) (t := 1/T/2) hL hT (by linarith) ht.2.2 (by positivity)
      (by field_simp; exact le_rfl)).trans (by linarith)
  refine (Soft.ideal_individual hL0 (by positivity) hb MeasurableSet.univ n).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [Set.univ_inter,Unfold.volume_cell hL0,ENNReal.toReal_ofReal (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1+1/b)*4*L^3)
  linarith only [hh,mul_le_mul_of_nonneg_left hn hb.le,mul_le_mul_of_nonneg_right hρ
    (pow_nonneg hL0.le 3)]

end Bulk.Dense
