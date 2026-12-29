module

public import Mathlib

/-!
# Propagating a conditional variance around a periodic trace

The orbit masses form a semigroup up to the folding constant. For a fixed
period the conditional variance carried by an interval is superadditive in
its length. We use nonnegative integrals throughout.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Block

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)

def conv (K M : E → E → ℝ≥0∞) (A B : E) : ℝ≥0∞ := ∫⁻ Y, K A Y * M Y B ∂ν

def pair (K M : E → E → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ A, ∫⁻ Y, K A Y * M Y A ∂ν ∂ν

variable {K M R : E → E → ℝ≥0∞} {c : ℝ≥0∞}

theorem pair_scale (hc : c ≠ ∞) (he : ∀ A B, c * M A B = R A B) :
    c * pair ν K M = pair ν K R := by
  unfold pair
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun A => ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun Y => by rw [mul_left_comm, he]

theorem pair_le (hc : c ≠ ∞) {U : E → E → ℝ≥0∞}
    (he : ∀ A B, K A B + M A B ≤ c * R A B) :
    pair ν K U + pair ν M U ≤ c * pair ν R U := by
  unfold pair
  rw [← lintegral_const_mul' _ _ hc]
  refine (le_lintegral_add _ _).trans (lintegral_mono fun A => ?_)
  rw [← lintegral_const_mul' _ _ hc]
  refine (le_lintegral_add _ _).trans (lintegral_mono fun Y => ?_)
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_left (he A Y) _

variable [SFinite ν]

theorem pair_comm (hK : Measurable (Function.uncurry K)) (hM : Measurable (Function.uncurry M)) :
    pair ν K M = pair ν M K := by
  unfold pair
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun Y => lintegral_congr fun A => mul_comm _ _
  · exact (hK.mul (hM.comp measurable_swap)).aemeasurable

theorem pair_slide (hK : Measurable (Function.uncurry K)) (hM : Measurable (Function.uncurry M))
    (hR : Measurable (Function.uncurry R)) :
    pair ν (conv ν K M) R = pair ν K (conv ν M R) := by
  unfold pair conv
  refine lintegral_congr fun A => ?_
  have h1 : ∀ B, Measurable fun Y => K A Y * M Y B :=
    fun _ => (hK.comp measurable_prodMk_left).mul (hM.comp measurable_prodMk_right)
  have h2 : ∀ Y, Measurable fun B => M Y B * R B A :=
    fun _ => (hM.comp measurable_prodMk_left).mul (hR.comp measurable_prodMk_right)
  simp_rw [← lintegral_mul_const _ (h1 _), ← lintegral_const_mul _ (h2 _)]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun Y => lintegral_congr fun B => mul_assoc _ _ _
  · exact (((hK.comp (measurable_const.prodMk measurable_snd)).mul
      (hM.comp measurable_swap)).mul (hR.comp (measurable_fst.prodMk measurable_const))).aemeasurable

theorem measurable_conv (hK : Measurable (Function.uncurry K))
    (hM : Measurable (Function.uncurry M)) : Measurable (Function.uncurry (conv ν K M)) := by
  have h : Measurable fun p : (E × E) × E => K p.1.1 p.2 * M p.2 p.1.2 :=
    (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hM.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact h.lintegral_prod_right'

def portion (J : ℕ) (P V : ℕ → E → E → ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  pair ν (V r) (P (J - r))

variable {ν} {P V : ℕ → E → E → ℝ≥0∞}

theorem portion_add (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hp : ∀ r, Measurable (Function.uncurry (P r))) (hv : ∀ r, Measurable (Function.uncurry (V r)))
    (hm : ∀ r s, 1 ≤ r → 1 ≤ s → ∀ A B, c * P (r + s) A B = conv ν (P r) (P s) A B)
    (hn : ∀ r s, 1 ≤ r → 1 ≤ s → ∀ A B, conv ν (V r) (P s) A B + conv ν (P r) (V s) A B ≤
      c * V (r + s) A B)
    {J r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hJ : r + s < J) :
    portion ν J P V r + portion ν J P V s ≤ portion ν J P V (r + s) := by
  let u := J - (r + s)
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h1 : c * portion ν J P V r = pair ν (conv ν (V r) (P s)) (P u) := by
    rw [portion, show J - r = s + u by dsimp [u]; omega, pair_scale ν hc' (hm s u hs hu),
      pair_slide ν (hv r) (hp s) (hp u)]
  have h2 : c * portion ν J P V s = pair ν (conv ν (P r) (V s)) (P u) := by
    rw [portion, show J - s = u + r by dsimp [u]; omega, pair_scale ν hc' (hm u r hu hr),
      pair_comm ν (hv s) (measurable_conv ν (hp u) (hp r)), pair_slide ν (hp u) (hp r) (hv s),
      pair_comm ν (hp u) (measurable_conv ν (hp r) (hv s))]
  rw [← ENNReal.mul_le_mul_iff_right hc hc', mul_add, h1, h2]
  exact pair_le ν hc' (hn r s hr hs)

omit [SFinite ν] in
theorem portion_mul {F : ℕ → ℝ≥0∞} {J : ℕ}
    (h : ∀ r s, 1 ≤ r → 1 ≤ s → r + s < J → F r + F s ≤ F (r + s))
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t * r < J) : t * F r ≤ F (t * r) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [Nat.succ_mul] at hJ
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact (add_le_add (ih (by omega)) le_rfl).trans (h _ _ (Nat.mul_pos ht hr) hr hJ)

end BoseGas2D.Gas.Block
