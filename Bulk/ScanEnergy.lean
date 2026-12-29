module

public import Bulk.ScanRate
public import Bulk.Pair
public import Bulk.SurviveArms
public import Bulk.FreePathsWalk

/-! # Moving an entire bridge against a fixed obstacle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

open Unfold Survive

def energyLoad (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (w c : Arm j) :=
  ENNReal.ofReal (legEnergy v L h m w c)

lemma measurable_energyLoad {Ω : Type*} [MeasurableSpace Ω] {w c : Ω → Arm j}
    (hv : Measurable v) (L h : ℝ) (m : ℕ) (hw : Measurable w) (hc : Measurable c) :
    Measurable fun x => energyLoad v L h m (w x) (c x) :=
  (measurable_legEnergy_comp hv L h m hw hc).ennreal_ofReal

lemma energy_period (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (w c : Arm j)
    (u t : Fin 3 → ℤ) :
    energyLoad v L h m (fun i => w i + period L u) (fun i => c i + period L t) =
      energyLoad v L h m w c := by
  simp only [energyLoad,legEnergy,add_sub_add_comm,← period_sub,pairValue_add_period]

lemma energy_average (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) (w c : Arm j) :
    ∫⁻ x in cell L, energyLoad v L h m (fun i => w i + x) c ≤
      ENNReal.ofReal (((j+1:ℝ)*h)*strength v) := by
  let g (i : Fin (j+1)) (x : Space) := pairValue v L (x-(c i-w i))
  calc
    _ ≤ ∫⁻ x in cell L, ENNReal.ofReal h * ∑ i, g i x := by
      apply lintegral_mono
      intro x
      dsimp only [energyLoad,legEnergy]
      rw [ENNReal.ofReal_mul hh.le,ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => ENNReal.toReal_nonneg)]
      refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
      dsimp only [g]
      rw [show x-(c i-w i) = w i + x - c i by abel]
      exact ENNReal.ofReal_toReal_le.trans (min_le_left _ _)
    _ = _ := by
      have hm (i) : Measurable (g i) :=
        (measurable_pairValue hv.measurable L).comp (measurable_id.sub_const _)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun i _ => hm i)]
      simp only [g,pair_integral hv hL,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (j+1:ℝ)*h),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (j+1:ℝ))]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ (j:ℝ)) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
      push_cast
      ring

lemma shift_arm (hh : 0 < h) (a z x : Space) {G : Arm j → ℝ≥0∞} (hg : Measurable G) :
    armIntegral h (a+x) (z+x) G =
      armIntegral h a z (fun w => G fun i => w i+x) := by
  letI : Fact (0 < h) := ⟨hh⟩
  have hg' : Measurable (fun w : Arm j => G fun i => w i+x) :=
    hg.comp (by fun_prop : Measurable (fun w : Arm j => fun i => w i+x))
  rw [FreePaths.armIntegral_eq_lintegral _ _ _ hg,
    FreePaths.armIntegral_eq_lintegral _ _ _ hg']
  refine lintegral_congr fun ω => ?_
  simp only [Function.comp_apply,add_right_comm a x _,add_sub_add_right_eq_sub]

end Bulk.Scan
