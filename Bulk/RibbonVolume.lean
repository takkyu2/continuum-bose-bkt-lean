module

public import Bulk.RibbonNice
public import Bulk.LoopBoundsBlocks
public import Bulk.LegsBasic

/-! # Normalizing the leg law without changing any unnormalized permutation weight -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open scoped ENNReal NNReal
open LoopBounds

variable {S ι : Type} [MeasurableSpace S] (ν : Measure S)

def normalize (ν : Measure S) := (ν Set.univ)⁻¹ • ν
def vol (ν : Measure S) := (ν Set.univ).toReal

lemma prob (h : ν Set.univ ≠ 0) (hf : ν Set.univ ≠ ⊤) :
    IsProbabilityMeasure (normalize ν) := by
  constructor
  rw [normalize,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h hf]

lemma integral_vol (h : ν Set.univ ≠ 0) (hf : ν Set.univ ≠ ⊤) (f : S → ℝ) :
    ∫ x, vol ν * f x ∂normalize ν = ∫ x, f x ∂ν := by
  have hp := ENNReal.toReal_pos h hf
  rw [normalize,vol,integral_smul_measure,smul_eq_mul,integral_const_mul,
    ENNReal.toReal_inv,inv_mul_cancel_left₀ hp.ne']

variable [Fintype ι]

lemma normalize_prod (h : ν Set.univ ≠ 0) (hf : ν Set.univ ≠ ⊤) :
    Measure.pi (fun _ : ι => normalize ν) =
      (ν Set.univ)⁻¹ ^ Fintype.card ι • Measure.pi (fun _ : ι => ν) := by
  let : IsFiniteMeasure ν := ⟨hf.lt_top⟩
  let := prob ν h hf
  refine Measure.pi_eq (fun s _ => ?_)
  simp only [normalize,smul_apply,smul_eq_mul,Measure.pi_pi,
    prod_mul_distrib,prod_const,card_univ]

lemma integral_prod_vol (h : ν Set.univ ≠ 0) (hf : ν Set.univ ≠ ⊤) (f : (ι → S) → ℝ) :
    ∫ X, vol ν ^ Fintype.card ι * f X ∂Measure.pi (fun _ : ι => normalize ν) =
      ∫ X, f X ∂Measure.pi (fun _ : ι => ν) := by
  have hp := ENNReal.toReal_pos h hf
  rw [normalize_prod ν h hf,vol,integral_smul_measure,smul_eq_mul,integral_const_mul,
    ENNReal.toReal_pow,ENNReal.toReal_inv,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

abbrev Leg (j : ℕ) := Fin (j+1) → Space

variable {L h : ℝ} {j : ℕ}

lemma all_legs (hL : 0 < L) (j : ℕ) :
    cellLegs L j Set.univ = ENNReal.ofReal (L^3) ^ (j+1) := by
  rw [cellLegs,Measure.pi_univ]
  simp [volume_cell hL]

lemma legs_pos (hL : 0 < L) (j : ℕ) : cellLegs L j Set.univ ≠ 0 := by
  rw [all_legs hL]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'

lemma legs_fin (hL : 0 < L) (j : ℕ) : cellLegs L j Set.univ ≠ ⊤ := by
  rw [all_legs hL]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma real_hop {t : ℝ} (hL : 0 < L) (ht : 0 < t) (x y : Space) : hop L t x y ≠ ⊤ :=
  pheat_ne_top hL ht _

lemma inner_le (hL : 0 < L) (hh : 0 < h) (x : Leg j) :
    inner L h x ≤ pheat L h 0 ^ j := by
  have hl := prod_le_prod (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin j))) =>
    hop_le hL hh (x i.castSucc) (x i.succ))
  simpa [LoopBounds.inner] using hl

lemma real_inner (hL : 0 < L) (hh : 0 < h) (x : Leg j) : inner L h x ≠ ⊤ :=
  ((inner_le hL hh x).trans_lt (ENNReal.pow_ne_top (pheat_ne_top hL hh _)).lt_top).ne

lemma real_arc {t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) (z : Space) (x : Leg j) :
    LoopBounds.arc L h t z x ≠ ⊤ :=
  ENNReal.mul_ne_top (real_inner hL hh x) (real_hop hL ht _ _)

end Bulk.Ribbon
