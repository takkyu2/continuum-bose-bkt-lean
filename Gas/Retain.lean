module

public import Gas.StockAffinity

/-! # Keeping the two marked edges in a sparse mask -/

public section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas

open Planar

variable {N : ℕ} [NeZero N]

lemma retain {p : ℝ} (hp : 0 ≤ p) {μ : Measure (Mask N)} [IsProbabilityMeasure μ]
    (h : ErasureBound p μ) (G : Set (Mask N)) (hG : 1/2 ≤ μ.real G) :
    ∃ ν : Measure (Mask N), IsProbabilityMeasure ν ∧ ErasureBound (2*p) ν ∧
      ∀ f : Mask N → ℝ, ∫ m, G.indicator f m ∂μ = μ.real G * ∫ m, f m ∂ν := by
  let ν := (μ G)⁻¹ • μ.restrict G
  have hm : 0 < μ.real G := by linarith
  have he : μ G ≠ 0 := fun h0 => by simp [measureReal_def,h0] at hm
  have hP : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel he (measure_ne_top _ _)]⟩
  refine ⟨ν,hP,fun S => ?_, fun f => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    let A := {m : Mask N | ∀ e ∈ S, m e = true}
    change ν.real A ≤ _
    have ha : ν.real A = (μ.real G)⁻¹ * (μ.restrict G).real A := by
      simp only [ν,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
    have hx : (μ.restrict G).real A ≤ μ.real A :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
    have hn : (μ.real G)⁻¹ ≤ (2:ℝ)^S.card := by
      refine le_trans (b := (2:ℝ)^1) ?_
        (pow_le_pow_right₀ (by norm_num) (Finset.card_pos.mpr hs))
      rw [pow_one, inv_le_iff_one_le_mul₀ hm]
      linarith
    rw [ha,mul_pow]
    exact mul_le_mul hn (hx.trans (h S)) measureReal_nonneg (by positivity)
  · rw [integral_indicator (Set.toFinite G).measurableSet]
    unfold ν
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv, ← measureReal_def,← mul_assoc,
      mul_inv_cancel₀ hm.ne',one_mul]

theorem two_ends {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    {μ : Measure (Mask N)} [IsProbabilityMeasure μ] (h : ErasureBound p μ)
    {M : ℕ} (a b : Vertex N) {x : ℝ} (hx : 0 ≤ x)
    (hc : ∀ (ν : Measure (Mask N)) [IsProbabilityMeasure ν], ErasureBound (2*p) ν →
      x ≤ ∫ m, currentAffinity (M-1) m a b ∂ν) :
    M / 8 * x ≤ ∫ m, openScore M m a b ∂μ := by
  let G := {m : Mask N | m (a,.east) = false ∧ m (b,.east) = false}
  let A (c : Vertex N) := {m : Mask N | m (c,.east) = true}
  have ha (c : Vertex N) : μ.real (A c) ≤ p := by
    simpa [A] using h {(c,.east)}
  have hG : 1/2 ≤ μ.real G := by
    have hu : Set.univ ⊆ G ∪ (A a ∪ A b) := by
      intro m _
      cases h1 : m (a,.east) <;> cases h2 : m (b,.east) <;> simp [G,A,h1,h2]
    have ht := (measureReal_mono (μ := μ) hu (measure_ne_top _ _)).trans (measureReal_union_le G (A a ∪ A b))
    rw [probReal_univ] at ht
    linarith [measureReal_union_le (μ := μ) (A a) (A b), ha a, ha b]
  obtain ⟨ν,hP,he,hν⟩ := retain hp h G hG
  have hid : (fun m => openScore M m a b) =
      G.indicator (fun m => M / 4 * currentAffinity (M-1) m a b) := by
    funext m
    simp [openScore,G,Set.indicator]
  rw [hid,hν,integral_const_mul]
  calc _ = 1/2 * (M/4*x) := by ring
    _ ≤ _ := mul_le_mul hG (mul_le_mul_of_nonneg_left (hc ν he) (by positivity)) (by positivity)
      measureReal_nonneg

end BoseGas2D.Gas
