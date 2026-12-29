module

public import Bulk.LocalTax

/-! # An upper bound for suppressing all the occupied boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Local

open MeasureTheory Finset Classical
open scoped ENNReal


open Removal
variable {L M q t b : ℝ} {k m n : ℕ} [NeZero k] {v : Space → ℝ≥0∞}

lemma counterterm (hv : Measurable v) (hL : 0 < L) (ht : 0 < t)
    (hcost : ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => Set.univ) f →
      q * (∫ X in cells (Fin n) L, charge L M b k X * f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy v L m) f) :
    ENNReal.ofReal (boseTrace L n (fun X => energy v L m X - (-(q*b)) * count L M k X) t) ≤
      ENNReal.ofReal (Real.exp (-(t * (q * (n-(k:ℝ)^3*M))))) *
        boseRegion L n Set.univ 0 (t/2) := by
  have hE := isPotential_energy hv L m n
  let W := fun X : Fin n → Space => (-(q*b)) * count L M k X
  have hW : IsPotential L W := isPotential_const_mul (count_pot hL M k) _
  rw [ofReal_boseTrace hL (isPotential_sub hE hW) ht]
  refine boseRegion_le_mul (Real.exp_pos _).le (fun f hf => peierlsTerm_le ht ?_)
  have hn := isNice_of_isTrial hf
  have hs := formEnergy_sub hL hE hW hn 0
  simp only [sub_zero,zero_mul] at hs
  rw [hs]
  have h₁ := hcost f hf
  have h₂ := formEnergy_zero_le hv hL m hn
  obtain ⟨B,hB⟩ := hW.bounded
  have hi := hn.sq.integrableOn_mul hL hW.measurable hB
  have h₃ : q * (∫ X in cells (Fin n) L, charge L M b k X * f X ^ 2) =
      q * (n-(k:ℝ)^3*M) * (∫ X in cells (Fin n) L, f X ^ 2) +
        (∫ X in cells (Fin n) L, W X * f X ^ 2) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((hn.sq.integrableOn hL).const_mul _) hi]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    unfold W charge
    ring
  linarith only [h₁,h₂,h₃]

end Bulk.Local
