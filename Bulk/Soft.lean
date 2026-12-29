module

public import Bulk.Profile
public import Bulk.DefectBoundArm
import Bulk.UnfoldHeat

/-!
# Uniform two-arm estimate for a bounded interaction

No assumptions on the endpoints are needed. The relative defect of the
two weights is at most the duration of one arm divided by the density.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace Bulk.Soft

variable [Profile]
open DefectBound

theorem pair_defect {ρ h η : ℝ} {j : ℕ} (hρ : 0 < ρ) (hh : 0 < h)
    (hη : (j + 1 : ℝ) * h / ρ ≤ η) (L s : ℝ) (hside : 2 < L) (m : ℕ) (a a' z z' : Space) :
    armIntegral h a z (fun w : Fin (j + 1) → Space => armIntegral h a' z' fun w' =>
      {w' | Confined (10 * s) w ∧ Confined (10 * s) w'}.indicator (fun w' =>
        ENNReal.ofReal (1 - Real.exp (-legEnergy (softCore ρ) L h m w w'))) w') ≤
      ENNReal.ofReal (η * (heat ((j + 1) * h) (z - a) * heat ((j + 1) * h) (z' - a'))) := by
  have ht : 0 < (j + 1 : ℝ) * h := by positivity
  have h1 := Unfold.heat_nonneg ht (z - a)
  have h2 := Unfold.heat_nonneg ht (z' - a')
  have hc : 0 < η := lt_of_lt_of_le (by positivity) hη
  have aux (w w' : Fin (j + 1) → Space) :
      ENNReal.ofReal (1 - Real.exp (-legEnergy (softCore ρ) L h m w w')) ≤ ENNReal.ofReal η := by
    apply ENNReal.ofReal_le_ofReal
    linarith [(leg_energy_le hρ hh.le hside m w w').trans hη,
      Real.add_one_le_exp (-legEnergy (softCore ρ) L h m w w')]
  refine le_trans (b := armIntegral h a z fun _ : Fin (j + 1) → Space =>
      armIntegral h a' z' fun _ : Fin (j + 1) → Space => ENNReal.ofReal η) ?_ ?_
  · refine armIntegral_mono (.of_forall fun w => armIntegral_mono (.of_forall fun w' => ?_))
    exact indicator_le (fun w' _ => aux w w') w'
  · rw [armIntegral_const hh, armIntegral_const hh, ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_mul h1]
    exact le_of_eq (by ac_rfl)

omit [Profile] in
/-- A very short arm rarely leaves its confinement ball, uniformly in its ends. -/
theorem escape_quarter {s h : ℝ} {j : ℕ} (hs : 0 < s) (hh : 0 < h)
    (hδ : (j + 1 : ℝ) * h ≤ s ^ 2 / 16) (a z : Space) (hz : ‖z - a‖ ≤ 6 * s) :
    armIntegral h a z ({w : Fin (j + 1) → Space | ¬ Confined (10 * s) w}.indicator 1) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 4) := by
  have ht : 0 < (j + 1 : ℝ) * h := by positivity
  have h1 : 56 ≤ Real.exp (7 * s ^ 2 / ((j + 1) * h)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : 55 ≤ 7 * s ^ 2 / ((j + 1) * h) := (le_div_iff₀ ht).2 (by linarith [sq_nonneg s])
    linarith
  have h2 : 14 * Real.exp (-7 * s ^ 2 / ((j + 1) * h)) ≤ 1 / 4 := by
    rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  refine (ContactBound.escape_le hh hs a z hz).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_right h2 (Unfold.heat_nonneg ht _)).trans_eq (by ring)

/-- Paying the interaction with every visiting leg and the cost of confinement. -/
theorem arm_lower {ρ L s h : ℝ} {n j : ℕ} (hρ : 0 < ρ) (hside : 2 < L) (hs : 0 < s) (hh : 0 < h)
    (hδ : (j + 1 : ℝ) * h ≤ s ^ 2 / 16) (m : ℕ) (O V : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Space) (a z : Space) (hz : ‖z - a‖ ≤ 6 * s)
    (hvis : ∀ i ∈ O, i ∉ V → ∀ w : Fin (j + 1) → Space, w 0 = a →
      Confined (10 * s) w → ¬ Contact L 1 w (c i))
    (hcost : (V.card : ℝ) * ((j + 1 : ℝ) * h / ρ) ≤ 1 / 4) :
    ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 2) ≤ armKernel (softCore ρ) L h m s O c a z := by
  classical
  have ht : 0 < (j + 1 : ℝ) * h := by positivity
  let E := fun (w : Fin (j + 1) → Space) i => legEnergy (softCore ρ) L h m w (c i)
  have hsum (w : Fin (j + 1) → Space) (hwa : w 0 = a) (hw : Confined (10 * s) w) :
      (∑ i ∈ O, E w i) ≤ 1 / 4 := by
    have h0 : ∀ i ∈ O, i ∉ V → E w i = 0 := by
      intro i hi hi'
      unfold E legEnergy
      rw [Finset.sum_eq_zero, mul_zero]
      intro k _
      have h1 : 1 < torusNorm L (w k - c i k) := lt_of_not_ge fun he =>
        hvis i hi hi' w hwa hw ⟨k, he⟩
      have hz : pairValue (softCore ρ) L (w k - c i k) = 0 := by
        rw [pairValue_eq (v := softCore ρ) (fun _ => by rw [softCore,softCore,Profile.even])]
        have ht (u : Fin 3 → ℤ) : 1 < ‖w k - c i k + period L u‖ :=
          h1.trans_le (ciInf_le (show BddBelow (Set.range fun u => ‖w k - c i k + period L u‖) from
            ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩) u)
        simp only [fun u => range_core ρ _ (ht u),tsum_zero]
      simp [hz]
    calc
      _ = ∑ i ∈ O ∩ V, E w i := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left fun i hi hi' =>
          h0 i hi (fun hf => hi' (Finset.mem_inter.2 ⟨hi, hf⟩))
      _ ≤ ∑ _i ∈ O ∩ V, (j + 1 : ℝ) * h / ρ :=
        Finset.sum_le_sum fun i _ => leg_energy_le hρ hh.le hside m w (c i)
      _ ≤ ∑ _i ∈ V, (j + 1 : ℝ) * h / ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
      _ ≤ _ := by rwa [Finset.sum_const, nsmul_eq_mul]
  let H := heat ((j + 1) * h) (z - a)
  have hH : 0 ≤ H := Unfold.heat_nonneg ht _
  let F (w : Fin (j + 1) → Space) := if Confined (10 * s) w then
    ∏ i ∈ O, ENNReal.ofReal (Real.exp (-E w i)) else 0
  let A := {w : Fin (j + 1) → Space | ¬Confined (10 * s) w}
  have hm : MeasurableSet A := (ContactBound.measurableSet_confined _ _).compl
  have h3 : ENNReal.ofReal (H * (3 / 4)) ≤ armIntegral h a z F + ENNReal.ofReal (H / 4) := by
    rw [ENNReal.ofReal_mul hH, show ENNReal.ofReal H =
      armIntegral h a z (fun _ : Fin (j + 1) → Space => 1) from (armIntegral_one hh a z).symm,
      armIntegral_one hh, ← armIntegral_const hh]
    refine le_trans ?_ (add_le_add (le_refl _) (escape_quarter hs hh hδ a z hz))
    rw [← armIntegral_add _ _ _ (measurable_one.indicator hm)]
    refine armIntegral_mono ?_
    filter_upwards [ae_startLegs a j] with w hw
    by_cases hc : Confined (10 * s) w
    · have h4 := hsum w hw hc
      refine le_trans ?_ le_self_add
      unfold F
      rw [if_pos hc, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
        ← Real.exp_sum, Finset.sum_neg_distrib]
      apply ENNReal.ofReal_le_ofReal
      linarith [Real.add_one_le_exp (-(∑ i ∈ O, E w i))]
    · rw [indicator_of_mem (show w ∈ A from hc), Pi.one_apply]
      exact (ENNReal.ofReal_le_one.mpr (by norm_num)).trans le_add_self
  have h4 := tsub_le_iff_right.mpr h3
  rw [← ENNReal.ofReal_sub _ (by positivity), show H * (3 / 4) - H / 4 = H / 2 by ring] at h4
  exact h4

end Bulk.Soft
