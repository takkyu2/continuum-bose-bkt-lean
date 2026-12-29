module

public import BoseGas2D.Planar.Shells

/-! # Quadratic cost of one additional shell

Separate the one-factor expectation, where oddness cancels the linear term. For a
rare part use its first moment for the last two terms of the expansion.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar.Shells.Data

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
variable {Y H : ℕ → (ι → ℝ) → ℝ} {S T : ℕ → Set ι} {δ : ℝ}

lemma one_block (D : Data ν Y H S T δ) (j : ℕ) :
    ‖∫ ω, block Y j 1 ω ∂(Measure.pi ν)‖ ≤ (2 * Real.pi * δ) ^ 2 := by
  let f (ω : ι → ℝ) := turn (Y j ω) - 1
  have hf : Integrable f (Measure.pi ν) :=
    .of_bound (D.measurable_factor j).aestronglyMeasurable 2
      (.of_forall fun ω => norm_turn_sub_one_le_two _)
  have h := (measurePreserving_neg_pi D.symm).integral_comp
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding f
  have he : ∀ ω, f (-ω) + f ω = -((‖f ω‖ ^ 2 : ℝ) : ℂ) := by
    intro ω
    unfold f
    rw [D.oddY, turn_neg]
    have hc : ‖turn (Y j ω)‖ ^ 2 = 1 := by rw [norm_turn,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply] at hc
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply Complex.ext <;> simp
    nlinarith
  have hneg : Integrable (fun ω => f (-ω)) (Measure.pi ν) :=
    .of_bound ((D.measurable_factor j).comp measurable_neg).aestronglyMeasurable 2
      (.of_forall fun ω => norm_turn_sub_one_le_two _)
  have hr : (∫ ω, f ω ∂(Measure.pi ν)) + (∫ ω, f ω ∂(Measure.pi ν)) =
      -((∫ ω, ‖f ω‖ ^ 2 ∂(Measure.pi ν) : ℝ) : ℂ) := by
    change ∫ ω, f (-ω) ∂(Measure.pi ν) = _ at h
    calc
      _ = (∫ ω, f (-ω) ∂(Measure.pi ν)) + ∫ ω, f ω ∂(Measure.pi ν) := by rw [h]
      _ = _ := by rw [← integral_add hneg hf]; simp only [he, integral_neg, integral_complex_ofReal]
  rw [← two_mul] at hr
  have hn := congrArg norm hr
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_neg,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (fun _ => sq_nonneg _))] at hn
  have hb : block Y j 1 = f := by funext ω; simp [block, f]
  rw [hb]
  refine le_trans ?_ (D.sq_factor j)
  change ‖∫ ω, f ω ∂Measure.pi ν‖ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂Measure.pi ν
  linarith [norm_nonneg (∫ ω, f ω ∂Measure.pi ν)]

lemma geom_square {a x : ℝ} (ha : 0 ≤ a) (hax : a^2 ≤ x) (has : a ≤ 1 / 8)
    {n : ℕ} (hn : 2 ≤ n) : a ^ n ≤ 64 * x * (1 / 8) ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,pow_add]
  exact (mul_le_mul hax (pow_le_pow_left₀ ha has _) (by positivity)
    ((sq_nonneg _).trans hax)).trans_eq (by ring)

lemma block_small (D : Data ν Y H S T δ) (hd : 0 ≤ δ) (hsmall : δ ≤ 1/1024)
    (j n : ℕ) (hn : 1 ≤ n) :
    ‖∫ ω, block Y j n ω ∂(Measure.pi ν)‖ ≤ 4096 * δ^2 * (1/8)^n := by
  have h : 2 * Real.pi * δ ≤ 8 * δ := by nlinarith [Real.pi_lt_four]
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rcases eq_or_lt_of_le hn with he | he
  · subst n
    exact (D.one_block j).trans (by nlinarith [sq_nonneg δ])
  · exact (D.norm_integral_block_le hd j n).trans
      ((geom_square (by positivity) h' (by linarith) he).trans_eq (by ring))

lemma rare_direct (D : Data ν Y H S T δ) (j n : ℕ) :
    ‖∫ ω, lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν)‖ ≤
      2 * 2 ^ n * (δ ^ 2 * (1/16)^j) := by
  have hs : MeasurableSet {ω | H j ω ≠ 0} :=
    (D.measH j (measurableSet_singleton 0)).compl
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ω, {ω | H j ω ≠ 0}.indicator (fun _ => (2 : ℝ) * 2^n) ω ∂(Measure.pi ν) := by
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((integrable_const _).indicator hs) (.of_forall fun ω => ?_)
      simp only [norm_mul,norm_lower,one_mul]
      by_cases h : H j ω = 0
      · simp [h, rare, turn_zero]
      · rw [Set.indicator_of_mem (by exact h)]
        exact mul_le_mul (norm_rare_le _ _ _ _) (norm_block_le _ _ _ _) (norm_nonneg _) (by positivity)
    _ = (Measure.pi ν).real {ω | H j ω ≠ 0} * (2 * 2 ^ n) := by
      rw [integral_indicator_const _ hs,smul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (D.rareH j) (by positivity)

lemma rare_small (D : Data ν Y H S T δ) (hd : 0 ≤ δ) (hsmall : δ ≤ 1/1024)
    (j n : ℕ) :
    ‖∫ ω, lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν)‖ ≤
      4096 * δ^2 * (1/4)^j * (1/8)^n := by
  rcases lt_or_ge n 2 with hn | hn
  · refine (D.rare_direct j n).trans ?_
    have h : (1/16 : ℝ)^j ≤ (1/4 : ℝ)^j := by gcongr; norm_num
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg δ))
      (by positivity : 0 ≤ (2:ℝ)*2^n)).trans ?_
    interval_cases n <;> nlinarith [show 0 ≤ δ^2*(1/4)^j by positivity]
  let r := √(4*Real.pi*δ)
  have hs : 4*Real.pi*δ ≤ 16*δ := by nlinarith [Real.pi_lt_four]
  have hr : 4*Real.pi*δ = r^2 := (Real.sq_sqrt (by positivity)).symm
  have hr' : r ≤ 1/8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  refine (D.norm_integral_rare_le hd (Real.sqrt_nonneg _) hr j n).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (geom_square (Real.sqrt_nonneg _) (hr.symm.le.trans hs) hr' hn) (by positivity :
      0 ≤ 2 * δ * (1/4)^j)).trans ?_
  linarith [show (0:ℝ) ≤ δ^2 * (1/4)^j * (1/8)^n by positivity]

end BoseGas2D.Planar.Shells.Data
