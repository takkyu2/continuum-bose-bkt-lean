module

public import Bulk.ForgeStrike

/-! # The incident cost of a frozen string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay (Paths)
open Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}
variable {U₁ U₂ : Finset Space} {π : Perm (Fin n)}
variable {N : ι → Measure (Paths n j)} {q : ℝ}


structure Includes (U : Finset Space) (S : Finset ι) (X : ι → Space) : Prop where
  inj : Set.InjOn X S
  mem : ∀ i ∈ S, X i ∈ U

lemma Includes.sum {U : Finset Space} (he : Includes U S X) (f : Space → ℝ≥0∞) :
    ∑ i ∈ S, f (X i) ≤ ∑ z ∈ U, f z := by
  rw [← sum_image he.inj]
  exact sum_le_sum_of_subset (image_subset_iff.mpr he.mem)

lemma total (hv : Measurable v) (g : Guard v C R) (hh : 0 < h)
    (hp : ∀ a ∈ S, Smooth L h B (X a) (Y a) (N a))
    (h₁ : Includes U₁ S X) (h₂ : Includes U₂ S Y) (P : Paths n j) (l : ℕ) :
    ∑ a ∈ S, ∫⁻ Q, ENNReal.ofReal (Inward.cross v L h l P Q) ∂N a ≤
      ENNReal.ofReal (C*B) * fee L h U₁ U₂ P := by
  refine le_trans (sum_le_sum fun a ha => cross hv g hh (hp a ha) P l) ?_
  simp only [← Finset.mul_sum,fee]
  apply mul_le_mul_right
  apply mul_le_mul_right
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  unfold face source
  split
  · exact h₁.sum _
  exact h₂.sum _

end Bulk.Forge
