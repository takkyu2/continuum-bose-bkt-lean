module

public import Bulk.RibbonPhysical
public import Bulk.RibbonTiles
public import Bulk.WarmPressure

/-! # Pass a signed comparison with the ideal gas through both continuum limits -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Limit Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L a b c η : ℝ} {n k : ℕ}
  {P : Finset (Fin n)} {f : ℝ → ℝ}

def expect (v : Space → ℝ≥0∞) (L : ℝ) (F : Perm (Fin n) → ℝ) :=
  boseMean v L 1 n (fun π _ => F π)

lemma transfer (hv : IsRepulsive v) (hL : 0 < L) (F : Perm (Fin n) → ℝ)
    (h : ∀ m j, let G := heatFlow hv.measurable hL m j
      (∑ π, F π * mass G π) ≤ a * (∑ π : Perm (Fin n), mass G π) + b * ∑ π : Perm (Fin n), bare G π) :
    expect v L F ≤ a + b * (partZ 0 L n / partZ v L n) := by
  have ht : (0:ℝ) < 1/1 := by norm_num
  have hz := Warm.zero_legal
  let H := fun _ : Perm (Fin n) => (1:ℝ)
  have h₁ {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (K : Perm (Fin n) → ℝ) :=
    Tag.tendsto_mass hL ht K (fun p => isDominated_boundedKernel hw.measurable L ht p)
      (tendsto_boundedKernel hw.measurable L ht)
  have he (w : Space → ℝ≥0∞) (hw : IsRepulsive w) :
      partZ w L n = Tag.mass L (planeKernel w L (1/1)) H := by
    rw [partZ,partitionFunction_zero hw.measurable hL one_pos,Complex.ofReal_re,← Tag.mass_one]
  rw [expect,Tag.mean_eq]
  change Tag.mass L (planeKernel v L (1/1)) F / partZ v L n ≤ _
  rw [div_le_iff₀ (partZ_pos hv hL n),add_mul,mul_assoc,div_mul_cancel₀ _ (partZ_pos hv hL n).ne']
  rw [he _ hv,he _ hz]
  refine le_of_tendsto_of_tendsto' (h₁ hv F) (((h₁ hv H).const_mul a).add ((h₁ hz H).const_mul b))
    fun m => ?_
  have h₂ {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (K : Perm (Fin n) → ℝ) :=
    Tag.tendsto_mass hL ht K (isDominated_gridKernel hw.measurable L ht m)
      (tendsto_gridKernel_energy hw.measurable L ht m)
  refine le_of_tendsto_of_tendsto' (h₂ hv F) (((h₂ hv H).const_mul a).add ((h₂ hz H).const_mul b))
    fun j => ?_
  have hh := mul_le_mul_of_nonneg_left (h m j) (by positivity : 0 ≤ (n ! : ℝ)⁻¹)
  simp only [grid_mass_eq,bare_eq] at hh
  simp only [Tag.mass,H,one_mul]
  linarith only [hh]

lemma marked (hv : IsRepulsive v) (hL : 0 < L) (hk : 0 < k) (hm : 0 < P.card)
    (hη : 0 < η) (hc : 1 ≤ c) (h₁ : Half.cost η ≤ c) (h₂ : Half.cost η ^ 2 ≤ c)
    (hf : Half.Probe f) (hg : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) (t : ℝ) :
    expect v L (fun π => residual P.card f π (active π P k)) ≤
      (Fintype.card (Half.Palette L (width η k)):ℝ) + 1 + 16*t +
      (16 * Real.exp (-t) * c^P.card) * (partZ 0 L n / partZ v L n) := by
  let := tiles_nonempty hL (width_pos hη hk)
  exact transfer hv hL _ (fun m j => marks _ (heat_bins hv.measurable hL hη hk h₁ h₂ m j) hc hm hf hg t)

end Bulk.Ribbon
