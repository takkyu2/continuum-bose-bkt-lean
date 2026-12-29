module

public import Bulk.ShiftFlat

/-! # Exact shift pairs on most planar masks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open BoseGas2D.Gas (Plane)
open Planar Currents
variable {n M : ℕ} [NeZero n]
open BoseGas2D.Gas.Sparse

lemma scroll_flux (x : ZMod n) (m : Mask n) (l : Coins n M) (z : Plane) :
    flux z (current (shift x m) (scroll x M l)) = flux z (current m l) := by
  unfold flux
  conv_rhs => rw [← Equiv.sum_comp (slide x)]
  rfl

lemma shift_hits (x : ZMod n) (m : Mask n) {z : Plane}
    (h : Hits M z (shift x m)) : Hits M z m := by
  intro A hA ha
  let S := A.map (scroll x M).toEmbedding
  have hs : S.card = A.card := card_map _
  apply h S (by rwa [hs])
  intro i hi j hj he
  obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_map.mp hj
  simp only [toEmbedding_apply,scroll_flux]
  refine ha i hi' j hj' ?_
  funext a
  have he' := congrFun he ((offset x).symm a)
  simpa only [toEmbedding_apply,shifted_div,Equiv.apply_symm_apply] using he'

theorem some_hits :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ (n : ℕ) [NeZero n], 2 ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound (4*p) μ →
          ∀ z : Plane, ¬(∀ᵐ m ∂μ, ¬Hits M z m) := by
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
  refine ⟨M,p,hm,hp,min_le_right _ _,fun n _ hn μ _ hμ z hbad => ?_⟩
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
          (hbad.mono (fun m hg => test m hg (hW m) (fun Y => hW1 Y m)
            (fun Y Z hZ => hflat Y Z hZ m)))).trans_eq ?_
        simp
  linarith

theorem most_hits :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ z : Plane, μ.real {m | ¬Hits M z m} < δ := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := some_hits
  refine ⟨M,p,hM,hp,hp1,fun δ hδ => ?_⟩
  obtain ⟨k,hk⟩ := amplify hp hp1 hδ
  refine ⟨max 2 k,fun n _ hn μ _ hμ z => ?_⟩
  by_contra! he
  obtain ⟨ν,hν,hb,ha⟩ := hk n ((le_max_right _ _).trans hn) μ hμ _ he
  refine h n ((le_max_left _ _).trans hn) ν hb z ?_
  filter_upwards [ha] with m hm
  obtain ⟨x,m',hg,rfl⟩ := hm
  exact fun hf => hg (shift_hits x m' hf)

end Bulk.RelayShift
