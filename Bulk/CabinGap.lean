module

public import Bulk.CabinVacuum
public import Bulk.CabinContact

/-! # Replacing both heat factors by a summable row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)


lemma returning (hb : 0 < β) {i w : Fin n} (hi : i < w) :
    crest ((w.val:ℝ)*β - i.val*β) * crest (n*β-((w.val:ℝ)*β-i.val*β)) ≤
      crest (n*β) * (units/(√β)^3) * row i w := by
  have hi' := show i.val < w.val from hi
  obtain ⟨he,hf⟩ := Arc.sub_vals hi
  have ha : 0 < (w-i).val := by omega
  have hc : 0 < (i-w).val := by omega
  have hs : (w-i).val+(i-w).val = n := by omega
  have ht := Arc.product ha hc hs
  have hn := Arc.vac_nn (w-i).val
  have hp := Arc.vac_nn (i-w).val
  have hr : vacuum (w-i).val * vacuum (i-w).val ≤ vacuum n * row i w := by
    unfold row; nlinarith only [ht,mul_nonneg hn hp]
  have h₁ : (w.val:ℝ)*β - i.val*β = (w-i).val*β := by
    rw [he,Nat.cast_sub hi'.le,sub_mul]
  have h₂ : (n:ℝ)*β - (w-i).val*β = (i-w).val*β := by
    have hu : ((w-i).val:ℝ)+(i-w).val = n := by exact_mod_cast hs
    linarith only [congrArg (· * β) hu]
  rw [h₁,h₂,scaled hb ha,scaled hb hc,scaled hb (by omega : 0 < n)]
  convert mul_le_mul_of_nonneg_left hr (sq_nonneg (units / (√β)^3)) using 1 <;> ring

end Bulk.Cabin
