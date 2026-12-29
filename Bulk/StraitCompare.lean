module

public import Bulk.StraitView

/-! # Comparison after conditioning on the marked cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
open Littoral
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas (links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
variable {G : Model S}  {w f : S → ℝ}
variable {δ ε H B : ℝ} {p : ℕ}

variable {F U : Root S} {A : ℕ} {D : Fin (i+1) → S}

lemma book_eq (G : Model S) (hF : Lawful F) (A N : ℕ) :
    book G A N F = ∑ i ∈ range N, ∫⁻ D, dens G.M G.E (finRotate (i+1)) D *
      total G (N-(i+1)) (view G F A D) ∂Measure.pi fun _ => G.μ := by
  rw [pages G hF]
  refine sum_congr rfl fun i _ => ?_
  let W := fun n D => if A ≤ i+1+n then slab G F i n D else 0
  have hm (n : ℕ) (_ : n ∈ range (N-(i+1)+1)) : Measurable (W n) := by
    unfold W;split
    · exact slab_meas G hF _ _
    exact measurable_const
  refine Eq.trans (b:=∑ n ∈ range (N-(i+1)+1), ∫⁻ D, W n D ∂Measure.pi fun _ => G.μ)
    (sum_congr rfl fun n _ => ?_) ?_
  · by_cases h : A ≤ i+1+n <;> simp [W,h,page_eq G hF]
  rw [← lintegral_finsetSum _ hm]
  refine lintegral_congr fun D => ?_
  rw [total,mul_sum]
  exact sum_congr rfl fun _ _ => slab_eq G hF _ _ D

theorem compare (hF : Lawful F) (hU : Lawful U) (hn : m ≤ N)
    (h : ∀ i < m, ∀ D : Fin (i+1) → S,
      total G (m-(i+1)) (view G F A D) ≤ total G (N-(i+1)) (view G U A D)) :
    book G A m F ≤ book G A N U := by
  rw [book_eq G hF,book_eq G hU]
  exact (sum_le_sum fun i hi => lintegral_mono fun D =>
    mul_le_mul_right (h i (mem_range.mp hi) D) _).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => bot_le)

end Bulk.Strait
