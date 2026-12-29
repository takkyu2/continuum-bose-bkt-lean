module

public import Bulk.ScanCharge
public import Bulk.Soft

/-! # Mean energy criterion for passing the confined arm test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

open DefectBound

lemma live (hv : IsRepulsive v) (hs : 0 < s) (hh : 0 < h)
    (hδ : (j + 1 : ℝ) * h ≤ s ^ 2 / 16) (m : ℕ) (O V : Finset (Fin n))
    (c : Fin n → Arm j) (a z : Space) (hz : ‖z - a‖ ≤ 6 * s)
    (hvis : ∀ i ∈ O, i ∉ V → ∀ w : Arm j, w 0 = a →
      Confined (10 * s) w → ¬ Contact L 1 w (c i))
    (hr : ∀ y, 1 < ‖y‖ → v y = 0)
    (hcost : ∑ i ∈ V, mean v L h m (c i) a z ≤ ENNReal.ofReal (1/4)) :
    ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 2) ≤ armKernel v L h m s O c a z := by
  have ht : 0 < (j + 1 : ℝ) * h := by positivity
  let E := fun i (w : Arm j) => energyLoad v L h m w (c i)
  have hm (i) : Measurable (E i) :=
    measurable_energyLoad (w:=fun x : Arm j => x) (c:=fun _ => c i)
      hv.measurable L h m measurable_id measurable_const
  have hsum (w : Arm j) (hwa : w 0 = a) (hw : Confined (10 * s) w) :
      (∑ i ∈ O, E i w) ≤ ∑ i ∈ V, E i w := by
    have h0 : ∀ i ∈ O, i ∉ V → E i w = 0 := by
      intro i hi hi'
      unfold E energyLoad legEnergy
      rw [Finset.sum_eq_zero, mul_zero,ENNReal.ofReal_zero]
      intro k _
      have h1 : 1 < torusNorm L (w k - c i k) := lt_of_not_ge fun he =>
        hvis i hi hi' w hwa hw ⟨k, he⟩
      have hzero : pairValue v L (w k - c i k) = 0 := by
        rw [pairValue_eq hv.even]
        have hB (u : Fin 3 → ℤ) : 1 < ‖w k - c i k + period L u‖ :=
          h1.trans_le (ciInf_le (show BddBelow (Set.range fun u => ‖w k - c i k + period L u‖) from
            ⟨0,by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩) u)
        simp only [fun u => hr _ (hB u),tsum_zero]
      simp [hzero]
    calc
      _ = ∑ i ∈ O ∩ V, E i w := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left fun i hi hi' =>
          h0 i hi (fun hf => hi' (Finset.mem_inter.2 ⟨hi, hf⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => zero_le
  let H := heat ((j + 1) * h) (z - a)
  have hH : 0 ≤ H := Unfold.heat_nonneg ht _
  let F (w : Arm j) := if Confined (10 * s) w then
    ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m w (c i))) else 0
  let A := {w : Arm j | ¬Confined (10 * s) w}
  have hA : MeasurableSet A := (ContactBound.measurableSet_confined _ _).compl
  have he : armIntegral h a z (fun w => ∑ i ∈ V, E i w) ≤ ENNReal.ofReal (H/4) := by
    rw [armIntegral_sum _ _ V hm, show H/4 = (1/4)*H by ring,ENNReal.ofReal_mul (by norm_num)]
    refine le_trans ?_ (mul_le_mul_left hcost (ENNReal.ofReal H))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (mean_mul hh v L m (c i) a z).symm.le
  have h3 : ENNReal.ofReal H ≤ armIntegral h a z F + ENNReal.ofReal (H / 4) +
      ENNReal.ofReal (H / 4) := by
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (Soft.escape_quarter hs hh hδ a z hz)) he)
    rw [← armIntegral_add _ _ _ (measurable_one.indicator hA),
      ← armIntegral_add _ _ _ (Finset.measurable_fun_sum V fun i _ => hm i)]
    change ENNReal.ofReal (heat ((j + 1) * h) (z-a)) ≤ _
    rw [← armIntegral_one hh]
    refine armIntegral_mono ?_
    filter_upwards [ae_startLegs a j] with w hw
    by_cases hc : Confined (10 * s) w
    · refine le_trans ?_ (add_le_add (show F w ≤ _ from le_self_add) (hsum w hw hc))
      simp only [F,if_pos hc,E,energyLoad]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
        ← Real.exp_sum,Finset.sum_neg_distrib,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          legEnergy_nonneg v L hh.le m w (c i)),← ENNReal.ofReal_add (Real.exp_pos _).le
          (Finset.sum_nonneg fun _ _ => legEnergy_nonneg v L hh.le m _ _)]
      exact ENNReal.one_le_ofReal.mpr (by
        linarith [Real.add_one_le_exp (-(∑ i ∈ O, legEnergy v L h m w (c i)))])
    · rw [indicator_of_mem (show w ∈ A from hc), Pi.one_apply]
      exact le_trans le_add_self le_self_add
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  have h4 := tsub_le_iff_right.mpr h3
  rw [← ENNReal.ofReal_sub _ (by positivity),show H-(H/4+H/4)=H/2 by ring] at h4
  exact h4

end Bulk.Scan
