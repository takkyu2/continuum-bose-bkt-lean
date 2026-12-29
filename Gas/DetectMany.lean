module

public import Gas.Detect
public import Gas.Translate

/-!
# Conditional cancellation with probability tending to one

The set where the conditional characteristic function is too large
is unchanged under translations. A positive-probability obstruction
would contradict the flat test applied to the conditioned law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace BoseGas2D.Gas.Phase

open Planar Currents Sparse

variable {n M : ℕ} [NeZero n]

def offset (x : ZMod n) : Equiv.Perm (Vertex n) :=
  Equiv.addRight (x,0)

def scroll (x : ZMod n) (M : ℕ) : Equiv.Perm (Coins n M) :=
  Equiv.arrowCongr (slide x).symm (Equiv.refl _)

theorem shifted_div (x : ZMod n) (m : Mask n) (l : Coins n M) (b : Vertex n) :
    divergence (current (shift x m) (scroll x M l)) b =
      divergence (current m l) (offset x b) := by
  unfold divergence
  conv_rhs => rw [← Equiv.sum_comp (slide x)]
  refine sum_congr rfl fun e _ => ?_
  have he : (slide x e).1 = offset x e.1 := by ext <;> simp [slide, offset]
  have ht : target (slide x e) = offset x (target e) := by
    obtain ⟨⟨y,z⟩, _|_⟩ := e <;> simp [target, slide, offset, add_right_comm]
  rw [he,ht]
  simp only [Equiv.apply_eq_iff_eq]
  rfl

theorem shifted_ph (z : Plane) (x : ZMod n) (m : Mask n) (l : Coins n M) :
    ph z (shift x m) (scroll x M l) = ph z m l := by
  unfold ph flux
  conv_rhs => rw [← Equiv.sum_comp (slide x)]
  rfl

theorem shift_damp {z : Plane} {q : ℝ} (x : ZMod n) (m : Mask n)
    (h : damp M z (shift x m) q) : damp M z m q := by
  intro g hg
  have he := h (fun d => g (d ∘ (offset x).symm)) (fun d => hg _)
  rw [← Equiv.sum_comp (scroll x M)] at he
  have hd (l : Coins n M) :
      divergence (current (shift x m) (scroll x M l)) ∘ (offset x).symm =
        divergence (current m l) := by
    funext b
    rw [Function.comp_apply, shifted_div, Equiv.apply_symm_apply]
  simpa only [shifted_ph, hd] using he

theorem some_damped :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ (n : ℕ) [NeZero n], 2 ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound (4*p) μ →
          ∀ z : Plane, |z 0| ≤ 1/2 → ¬(∀ᵐ m ∂μ, ¬damp M z m (rate z)) := by
  obtain ⟨τ,hτ,h⟩ := flat_test
  obtain ⟨M,hM⟩ := exists_nat_gt (1/(τ/2))
  have hM0 : (0:ℝ) < M := (by positivity : (0:ℝ) < 1/(τ/2)).trans hM
  have hm : 1 ≤ M := Nat.cast_pos.mp hM0
  have : NeZero M := ⟨by omega⟩
  have hs : 3/(4*(M:ℝ)) ≤ (√(τ/2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM
    linarith
  let p := min (τ / 8) 1
  have hp : 0 < p := by unfold p; positivity
  refine ⟨M,p,hm,hp,min_le_right _ _,fun n _ hn μ _ hμ z hz hbad => ?_⟩
  have he : (√(τ/2)) ^ 2 + 4*p ≤ τ := by
    rw [Real.sq_sqrt (by positivity)]
    linarith [show p ≤ τ/8 from min_le_left _ _]
  obtain ⟨W,hW,hW1,_,_,hflat,w,hw,hmean⟩ :=
    h n hn _ _ (by positivity : 0 ≤ 4*p) he μ hμ _ (errorLaw_report (n := n) M hs)
  have h0 : (w : ℂ) = ∫ m, maskMean M m (fun Y => W Y m) 0 0 ∂μ := by
    rw [← integral_expectation (M := M) μ hW hW1 0 0]
    have : ∀ θ : Vertex n → UnitAddCircle, char 0 θ = 1 := fun θ => by
      simp [char, TurnExp.eTurn_zero]
    simp [hmean, this, TurnExp.eTurn_zero]
  have hx : w ≤ 1/4 := by
    calc w ≤ ‖(w:ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ ≤ 1/4 := by
        rw [h0]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae Integrable.of_finite (integrable_const (1/4:ℝ))
          (hbad.mono (fun m hg => detect m hz hg (hW m) (fun Y => hW1 Y m)
            (fun Y Z hZ => hflat Y Z hZ m)))).trans_eq ?_
        simp
  linarith

theorem most_damped :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ z : Plane, |z 0| ≤ 1/2 → μ.real {m | ¬damp M z m (rate z)} < δ := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := some_damped
  refine ⟨M,p,hM,hp,hp1,fun δ hδ => ?_⟩
  obtain ⟨k,hk⟩ := amplify hp hp1 hδ
  refine ⟨max 2 k,fun n _ hn μ _ hμ z hz => ?_⟩
  by_contra! he
  obtain ⟨ν,hν,hb,ha⟩ := hk n ((le_max_right _ _).trans hn) μ hμ _ he
  refine h n ((le_max_left _ _).trans hn) ν hb z hz ?_
  filter_upwards [ha] with m hm
  obtain ⟨x,m',hg,rfl⟩ := hm
  exact fun hf => hg (shift_damp x m' hf)

end BoseGas2D.Gas.Phase
