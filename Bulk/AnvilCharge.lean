module

public import Bulk.AnvilLoss

/-! # A joint bound independent of the threshold count -/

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


lemma charge (hc : 0 < c)
    (h : ∀ A : Finset ι, ∑ S : Finset ι with A ⊆ S, w S ≤ K^A.card * V)
    (hp : ∀ z ∈ Z₀, ∀ t ∈ Z₀, z ≠ t → Disjoint (R₀ z) (R₀ t))
    (hi : ∀ z ∈ Z₀, Disjoint I₀ (R₀ z))
    (hr : ∀ z ∈ Z₀, 2*c ≤ (R₀ z).card) :
    ∑ S, claim c R₀ w Z₀ I₀ S ≤
      (2*K)^Z₀.card * (K^I₀.card * V) := by
  induction Z₀ using Finset.induction_on generalizing I₀ with
  | empty =>
    simpa [claim,sum_filter] using h I₀
  | @insert z W hz ih =>
    have hp' : ∀ t ∈ W, ∀ u ∈ W, t ≠ u → Disjoint (R₀ t) (R₀ u) :=
      fun t ht u hu => hp _ (mem_insert_of_mem ht) _ (mem_insert_of_mem hu)
    have hr' : ∀ t ∈ W, 2*c ≤ (R₀ t).card := fun _ ht => hr _ (mem_insert_of_mem ht)
    have hi' : ∀ t ∈ W, Disjoint I₀ (R₀ t) := fun _ ht => hi _ (mem_insert_of_mem ht)
    obtain ⟨J,hJ,hc'⟩ := exists_subset_card_eq (hr z (mem_insert_self ..))
    apply (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hc.ne' : (c:ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _)).mp
    rw [Finset.mul_sum]
    refine le_trans (sum_le_sum fun S _ => hit w W I₀ S hJ hc') ?_
    rw [sum_comm]
    refine le_trans (b:=∑ _i ∈ J, (2*K)^W.card * (K^(I₀.card+1) * V))
      (sum_le_sum fun i hii => ?_) ?_
    · have hu : i ∉ I₀ := fun hx => disjoint_left.mp (hi z (mem_insert_self ..)) hx (hJ hii)
      have hs (t : Point) (ht : t ∈ W) : Disjoint (insert i I₀) (R₀ t) := by
        rw [disjoint_insert_left]
        exact ⟨disjoint_left.mp (hp z (mem_insert_self ..) t (mem_insert_of_mem ht)
          (fun e => hz (e.symm ▸ ht))) (hJ hii),hi' t ht⟩
      simpa only [card_insert_of_notMem hu] using ih hp' hs hr'
    rw [sum_const,hc',nsmul_eq_mul,card_insert_of_notMem hz,pow_succ,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

end Bulk.Anvil
