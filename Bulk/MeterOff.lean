module

public import Bulk.MeterMix

/-! # From vertex failures to sets of erased edges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}
open Rail
variable {ι : Type} [Fintype ι] [DecidableEq ι] {π : Perm ι} {D : Ω → Board ι k}
    {M c : ℕ} {r : ℝ} {U V : ℝ≥0∞} {I S : Finset (Vertex k)}


lemma equal {H : Board ι k} (T : Finset (Edge k)) (c : ι → Route.Paint) :
    off T (flag H π M c) = vacant (T.image Prod.fst) (flag H π M c) := by
  refine congrArg mark (propext ⟨?_,?_⟩)
  · intro h x hx d
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact h e he
  exact fun h e he => h _ (mem_image_of_mem _ he) _

lemma all_off (w : Ω → ℝ≥0∞) (D : Ω → Board ι k) (π : Perm ι) (M : ℕ)
    (r : ℝ) (T : Finset (Edge k)) :
    pay w D r π M (off T) = pay w D r π M (vacant (T.image Prod.fst)) := by
  simp only [pay,bits,equal]

lemma mix_le (h : ∀ i, Bounded (D i) r) (hw : ∑ i, w i ≠ ∞)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : ∀ S : Finset (Vertex k), (∀ x ∈ S, x ∉ F) →
      pay w D r π M (vacant S) ≤ ENNReal.ofReal ((p^4)^S.card) * ∑ i, w i)
    {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ENNReal.ofReal (worstMean p F f) * ∑ i, w i ≤ pay w D r π M f := by
  rw [← same h π M hf,← mass h π]
  refine weighted (by rw [mass h];exact hw) hp _ ?_ hf
  intro T ht
  rw [same (f:=off T) h π M (fun _ => mark_nn _),mass h π,all_off]
  have hx : ∀ x ∈ T.image Prod.fst, x ∉ F := by
    intro x he
    obtain ⟨e,hh,rfl⟩ := mem_image.mp he
    exact ht _ hh
  refine (hs _ hx).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hp hp' (card_le_four_mul _)

end Bulk.Meter
