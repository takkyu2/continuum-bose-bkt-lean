module

public import Bulk.ShoreSort

/-! # Peeling one cycle from a threshold event at any density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector relabel card_block)
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {f : S → ℝ} {a b t : ℝ} {B n i k : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem peel (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (h0 : ∀ w w', 0 ≤ E w w') (hs : ∀ w w', E w w' = E w' w)
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (n : ℕ) (a : ℝ) :
    ENNReal.ofReal a * tail ν M E B f n a ≤
      ∑ i ∈ range (min n B), bead ν M f i * tail ν M E B f (n-(i+1)) (a-((i+1:ℕ):ℝ)) := by
  cases n with
  | zero =>
    rw [tail,mul_left_comm,Finset.mul_sum]
    refine le_trans (mul_le_mul_right (sum_le_sum
      (fun π _ => mark_cap hM hE hf hf₀ π)) _) ?_
    simp
  | succ n =>
    have he : range (min (n+1) B) = (range (n+1)).filter (fun i => i < B) := by
      ext; simp
    rw [he,sum_filter]
    refine le_trans (sorted hM hE hf hf₀ n) (sum_le_sum fun i _ => ?_)
    refine le_trans (mul_le_mul_right (sum_le_sum
      (fun σ _ => drain hM hE h0 hs hf hf₁ i σ)) _) ?_
    by_cases hi : i < B
    · rw [if_pos hi, Nat.succ_sub_succ_eq_sub,tail,mul_left_comm (bead ν M f i),Finset.mul_sum]
      simp [hi,Finset.mul_sum]
    · simp [hi]

end Bulk.Shore
