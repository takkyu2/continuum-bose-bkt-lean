module

public import Bulk.KilnKept

/-! # Support and heat domination under screening -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Kiln
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Cabin
variable {q M ξ : ℝ} {U₁ U₂ : Finset Space}
variable {F : Plan ha v C R L h r s A H b M D ε ξ q}


lemma supported (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) :
    ∀ᵐ P ∂law ha v L h r ε l E U₁ U₂ x y, Inside L r x P ∧ Safe L h r ε U₁ U₂ x y P := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff (meas hv ..)]
  filter_upwards [room_ae ha L h r x y] with P hP he
  refine ⟨hP,?_⟩
  by_contra hn
  exact he (by simp [weight,weighted,clean,hn])

lemma one (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) (P : Paths n j) :
    weight v L h r ε l E U₁ U₂ x y P ≤ 1 := by
  unfold weight weighted clean
  split
  · rw [one_mul];exact cheap v L hh l E P
  rw [zero_mul];exact zero_le

lemma smooth (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    Smooth L h (factor s C A H) x y (law ha v L h r ε l E U₁ U₂ x y) := by
  have ht := duration_pos F.step a
  have hp : 0 < duration h a/2 := by positivity
  have hs := room_smooth ha F.step hp (lt_of_le_of_lt (by gcongr;linarith) F.box) le_rfl r x y
  have hu : ENNReal.ofReal (crest (duration h a/2)) ≤
      value ha v L h r ε l E U₁ U₂ x y * ENNReal.ofReal (factor s C A H) := by
    refine le_trans ?_ (mul_le_mul_left (low F e l) _)
    have := reward_pos s C A H
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (crest_pos ht).le)]
    apply ENNReal.ofReal_le_ofReal
    refine (half_crest ht).trans (le_of_eq ?_)
    unfold factor inflation;field_simp
  intro i u t' ht' z
  have hm : Measurable (fun P : Paths (k+1) j => hop L t' (P i u) z) := by fun_prop
  rw [law,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (meas F.meas ..) hm]
  have hn := fin F.toFit ε l E U₁ U₂ x y
  apply (ENNReal.mul_le_mul_iff_right (pos F e l).ne' hn).mp
  rw [← mul_assoc,ENNReal.mul_inv_cancel (pos F e l).ne' hn,one_mul,← mul_assoc]
  refine (lintegral_mono (fun P => mul_le_of_le_one_left' (one v L F.step r ε l E U₁ U₂ x y P))).trans ?_
  exact (hs i u t' ht' z).trans (mul_le_mul_left hu _)

end Bulk.Kiln
