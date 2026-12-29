module

public import Bulk.EnvironmentMean
public import Bulk.DiskArea
import Bulk.SlabMean
import Bulk.UnfoldLegs

/-!
# A separation parameter for auxiliary marked paths

At fixed volume and mesh there are finitely many cut coordinates. Their reference
law has no coincidences, even modulo periods. Thus a positive separation parameter
can be chosen after fixing the mesh and any desired error budget. This parameter
enters the extraction only, never the potential or the Gibbs measure.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace Bulk.Soft

variable {n j : ℕ} {L T : ℝ} {v : Space → ℝ≥0∞}

def Apart (L r : ℝ) (w : Legs n j) : Prop :=
  ∀ (i i' : Fin n), i ≠ i' → ∀ a, r < torusNorm L (w i a - w i' a)

theorem measurable_apart (L r : ℝ) (n j : ℕ) :
    MeasurableSet {w : Legs n j | Apart L r w} := by
  simp only [Apart, ofPred_forall]
  exact .iInter fun i => .iInter fun i' => .iInter fun _ => .iInter fun a =>
    measurableSet_lt measurable_const ((Unfold.measurable_torusNorm L).comp (by fun_prop))

theorem ae_avoid (L : ℝ) (a : Fin (j + 1)) (z : Space) :
    ∀ᵐ w ∂planeLegs L j, w a ≠ z := by
  let μ : Fin (j + 1) → Measure Space := fun k => if k = 0 then volume.restrict (cell L) else volume
  have : ∀ k, SigmaFinite (μ k) := by intro k; unfold μ; split <;> infer_instance
  have : NullSingletonClass (μ a) := by unfold μ; split <;> infer_instance
  exact Measure.ae_eval_ne μ a z

theorem ae_shift_avoid (L : ℝ) (i i' : Fin n) (h : i ≠ i') (a : Fin (j + 1)) (z : Space) :
    ∀ᵐ w : Legs n j ∂Measure.pi (fun _ => planeLegs L j), w i a ≠ w i' a - z := by
  let μ := fun _ : Fin n => planeLegs L j
  let b : {l : Fin n // l = i'} := ⟨i', rfl⟩
  let c : {l : Fin n // ¬ l = i'} := ⟨i, h⟩
  have H := measurePreserving_piEquivPiSubtypeProd μ (fun l => l = i')
  refine H.quasiMeasurePreserving.ae (p := fun x => x.2 c a ≠ x.1 b a - z) ?_
  refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
  · let X := ({l : Fin n // l = i'} → Fin (j + 1) → Space) ×
        ({l : Fin n // ¬ l = i'} → Fin (j + 1) → Space)
    exact (measurableSet_eq_fun (f := fun x : X => x.2 c a) (g := fun x : X => x.1 b a - z)
      (by unfold X; fun_prop) (by unfold X; fun_prop)).compl
  · exact .of_forall fun x => (Measure.tendsto_eval_ae_ae (i := c)
      (μ := fun l => μ l.val)).eventually (ae_avoid L a (x b a - z))

theorem ae_apart (hL : 0 < L) (n j : ℕ) :
    ∀ᵐ w : Legs n j ∂Measure.pi (fun _ => planeLegs L j), Apart L 0 w := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun i' => ae_all_iff.2 fun h => ae_all_iff.2 fun a => ?_
  filter_upwards [ae_all_iff.2 fun u => ae_shift_avoid L i i' h a (period L u)] with w hw
  obtain ⟨u, hu⟩ := exists_torusNorm_eq hL (w i a - w i' a)
  rw [hu, norm_pos_iff]
  intro he
  exact hw u (by linear_combination (norm := abel) he)

open Classical in
theorem choose_guard (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (m n j : ℕ) {q R : ℝ} (hq : 0 < q) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      gridMean v L T m (fun w : Legs n j => if Apart L r w then 0 else 1) ≤ ENNReal.ofReal q := by
  let r : ℕ → ℝ := fun l => 1 / (l + 1 : ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun l (w : Legs n j) => legsWeight v L T m w * (if Apart L (r l) w then 0 else 1)
  let μ : Measure (Legs n j) := Measure.pi (fun _ => planeLegs L j)
  have hlim : Tendsto (fun l => ∫⁻ w, F l w ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence (fun w => legsWeight v L T m w) ?_ ?_ ?_ ?_
    · exact fun l => (Environment.measurable_legsWeight hv.measurable hL hT m n j).mul
        (.ite (measurable_apart L (r l) n j) measurable_const measurable_const)
    · exact fun l => .of_forall fun w => by unfold F; split <;> simp
    · unfold μ
      rw [Slab.lintegral_legsWeight hv.measurable hL hT]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    · filter_upwards [ae_apart hL n j] with w hw
      have hp : ∀ᶠ l in atTop, Apart L (r l) w :=
        eventually_all.2 fun i => eventually_all.2 fun i' => eventually_all.2 fun h =>
          eventually_all.2 fun a => hr.eventually_lt_const (hw i i' h a)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp] with l hl
      simp [F, hl]
  have hpos : (n ! : ℝ≥0∞) * gridPart v L T m j n ≠ 0 := by
    rw [Slab.factorial_mul_gridPart, Slab.lintegral_legsWeight hv.measurable hL hT]
    exact mul_ne_zero (Slab.factorial_ne_zero' n)
      (ENNReal.ofReal_pos.mpr (Slab.gridTrace_energy_pos hv.measurable hL hT m j)).ne'
  have hlim' := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.inv_ne_top.mpr hpos))
  rw [mul_zero] at hlim'
  obtain ⟨l, hl, h⟩ := ((hr.eventually_le_const hR).and
    (hlim'.eventually_le_const (ENNReal.ofReal_pos.mpr hq))).exists
  exact ⟨r l, by unfold r; positivity, hl, h⟩


open Classical in
/-- A single guard works for all sets of boxes simultaneously. -/
theorem guard_for_boxes (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (m n j k : ℕ) [NeZero k] {q R C ρ ν A : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) (hC : 0 < C) (hρ : 0 < ρ)
    (hν : 0 < ν) (hA : 0 ≤ A) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ L / k ∧ 140608 * C * ρ * r ^ 3 ≤ ν ∧
      ∀ (U : Finset (Fin 3 → ZMod k)) (_ : U.Nonempty) (a : Fin (j + 1)),
        gridMean v L T m (fun w : Legs n j => if ∀ b ∈ U,
          A < (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
            ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ r).card
              then 1 else 0) ≤ ENNReal.ofReal (q ^ U.card) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  obtain ⟨r, hr, hr0, h⟩ := choose_guard hv hL hT m n j
    (pow_pos hq (Fintype.card (Fin 3 → ZMod k)))
    (by positivity : 0 < min (min R 1) (min (L / k) √(ν / (140608 * C * ρ))))
  obtain ⟨⟨hrR, hr1⟩, hrs, hrA⟩ := show (r ≤ R ∧ r ≤ 1) ∧ r ≤ L / k ∧ r ≤ √(ν / (140608 * C * ρ)) by
    simpa only [le_min_iff] using hr0
  refine ⟨r, hr, hrR, hrs, ?_, ?_⟩
  · rw [← le_div_iff₀' (by positivity)]
    exact (pow_le_pow_of_le_one hr.le hr1 (by decide : 2 ≤ 3)).trans
      ((pow_le_pow_left₀ hr.le hrA 2).trans_eq (Real.sq_sqrt (by positivity)))
  intro U hU a
  refine le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_of_le_one hq.le hq1 (Finset.card_le_univ U))))
  apply Environment.gridMean_mono
  intro w
  by_cases hw : Apart L r w
  · obtain ⟨b, hb⟩ := hU
    have h0 : (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
        ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ r) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro i _ ⟨_, i', hi', he⟩
      exact (hw i i' hi'.symm a).not_ge he
    rw [if_neg (fun he => ?_)]
    · exact zero_le
    · have he' := he b hb
      rw [h0, Finset.card_empty, Nat.cast_zero] at he'
      exact hA.not_gt he'
  · rw [if_neg hw]
    split <;> simp

end Bulk.Soft
