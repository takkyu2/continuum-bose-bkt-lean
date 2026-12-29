module

public import Bulk.AnvilBoard

/-! # Losing half the initial supply requires many discarded rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anvil
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {ξ : ℝ} {V₁ V₂ : Finset Space}
    {F : Kiln.Plan ha v C R L h r s A H b M D ε ξ q}
variable [Fintype ι] [DecidableEq ι] {R₀ : Point → Finset ι} {Z₀ : Finset Point}
    {I₀ : Finset ι} {w : Finset ι → ℝ≥0∞}


omit [Fintype ι] in
lemma hit (w : Finset ι → ℝ≥0∞) (Z₀ : Finset Point) (I₀ S : Finset ι)
    {z : Point} {J : Finset ι} (hj : J ⊆ R₀ z) (hc : J.card = 2*c) :
    (c:ℝ≥0∞) * claim c R₀ w (insert z Z₀) I₀ S ≤ ∑ i ∈ J, claim c R₀ w Z₀ (insert i I₀) S := by
  by_cases he : I₀ ⊆ S ∧ ∀ t ∈ insert z Z₀, Drop c R₀ S t
  · have hh := he.2 z (mem_insert_self ..)
    have hv : (J \ S).card < c :=
      lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff hj (Subset.refl S))) hh
    have hk : c ≤ (J ∩ S).card := by
      have ht := card_sdiff_add_card_inter J S
      omega
    have hx : (c:ℝ≥0∞) ≤ (J ∩ S).card := by exact_mod_cast hk
    refine le_trans (mul_le_mul_left hx _) ?_
    rw [claim,ite_eq_left he,← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset (inter_subset_left (s₁:=J) (s₂:=S)))
    rw [claim,ite_eq_left (show insert i I₀ ⊆ S ∧ ∀ z ∈ Z₀, Drop c R₀ S z from
      ⟨insert_subset (mem_inter.mp hi).2 he.1,fun _ ht => he.2 _ (mem_insert_of_mem ht)⟩)]
  rw [claim,ite_eq_right he,mul_zero]
  exact bot_le

end Bulk.Anvil
