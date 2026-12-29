module

public import Bulk.MeterTarget

/-! # Unnormalized weights and linear tests of the mask distribution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}


def eval (w : Ω → ℝ≥0∞) (Y : Ω → Mask k) (f : Mask k → ℝ) :=
  ∑ i, w i * ENNReal.ofReal (f (Y i))

omit [NeZero k] in
lemma convert_le (hw : ∑ i, w i ≠ ∞) (Y : Ω → Mask k) (q : ℝ) (hq : 0 ≤ q)
    (f : Mask k → ℝ) (hf : ∀ m, 0 ≤ f m)
    (he : eval w Y f ≤ ENNReal.ofReal q * ∑ i, w i) :
    (∑ i, (w i).toReal * f (Y i)) ≤ q * ∑ i, (w i).toReal := by
  have hi (i) := ENNReal.sum_ne_top.mp hw i (mem_univ i)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) he
  rw [eval,ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (hi i) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hq,ENNReal.toReal_sum (fun i _ => hi i)] at h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hf _)] using h

lemma weighted (hw : ∑ i, w i ≠ ∞) (hp : 0 ≤ p) (Y : Ω → Mask k)
    (hr : ∀ S : Finset (Edge k), (∀ e ∈ S, e.1 ∉ F) →
      eval w Y (off S) ≤ ENNReal.ofReal (p^S.card) * ∑ i, w i)
    {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ENNReal.ofReal (worstMean p F f) * ∑ i, w i ≤ eval w Y f := by
  refine ofReal_mul_sum_le hw (rate hp F hf) ?_
  let W := ∑ i, (w i).toReal
  rcases (show 0 ≤ W from sum_nonneg fun _ _ => ENNReal.toReal_nonneg).eq_or_lt with hx|hx
  · rw [← show 0 = ∑ i, (w i).toReal from hx,mul_zero]
    exact sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hf _)
  let l := fun i => (w i).toReal / W
  have hl : UnitLaw l := by
    refine ⟨fun i => div_nonneg ENNReal.toReal_nonneg hx.le,?_⟩
    exact (sum_div ..).symm.trans (div_self hx.ne')
  have he (g : Mask k → ℝ) : avg l (fun i => g (Y i)) = (∑ i, (w i).toReal * g (Y i))/W := by
    simp only [avg,l,div_mul_eq_mul_div,← sum_div]
  refine (le_div_iff₀ hx).mp ((normalized (F:=F) hl Y ?_ hf).trans_eq (he _))
  intro S hs
  rw [he,div_le_iff₀ hx]
  exact convert_le hw Y _ (pow_nonneg hp _) _ (fun _ => mark_nn _) (hr S hs)

end Bulk.Meter
