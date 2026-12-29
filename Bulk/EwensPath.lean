module

public import Bulk.EwensBalance

/-! # A uniformly bounded transposition sum for any fixed permutation of the sample -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open Half (score reverseScore pick)

abbrev Action (ι : Type) := Perm ι → ι → ι → ℝ

def Within (H : Action ι) (M : ℝ) := ∀ π i j, 0 ≤ H π i j ∧ H π i j ≤ M

def net (u : ι → V) (H : Action ι) (π : Perm ι) := score u H π - reverseScore u H π

lemma net_add (u : ι → V) (H G : Action ι) (π : Perm ι) :
    net u (fun σ i j => H σ i j + G σ i j) π = net u H π + net u G π := by
  simp only [net,Half.score,reverseScore,mul_add,sum_add_distrib];ring

lemma net_scale (u : ι → V) (H : Action ι) (r : ℝ) (π : Perm ι) :
    net u (fun σ i j => r * H σ i j) π = r * net u H π := by
  simp only [net,Half.score,reverseScore,mul_sub,mul_sum,mul_left_comm r]

lemma net_avg {D : Type} [Fintype D] (u : ι → V) (H : D → Action ι)
    (p : D → ℝ) (π : Perm ι) :
    net u (fun σ i j => avg p fun d => H d σ i j) π = avg p (fun d => net u (H d) π) := by
  simp only [net,Half.score,reverseScore,avg_sub,avg_sum,avg_left]

lemma path (σ : Perm J) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V] (u : ι → V)
      {F : RelationTest J}, Bounded F → ∃ H : Action ι, Within H K ∧ ∀ π,
      pool u (shifted F 1 π) = pool u (shifted F σ π) + net u H π := by
  induction σ using Perm.swap_induction_on' with
  | one =>
    refine ⟨0,le_rfl,?_⟩
    intro ι V _ _ _ u F _
    exact ⟨fun _ _ _ => 0,fun _ _ _ => ⟨le_rfl,le_rfl⟩,fun π => by
      simp [net,Half.score,reverseScore]⟩
  | mul_swap σ a b hab ih =>
    obtain ⟨K,hK,h⟩ := ih
    refine ⟨K+1,by positivity,?_⟩
    intro ι V _ _ _ u F hF
    obtain ⟨H,hH,ht⟩ := h u hF
    let G := conditioned u a b (shifted F σ)
    have hG : Within G 1 := conditioned_mem u a b hF σ
    refine ⟨fun τ i j => H τ i j + G τ i j,fun τ i j =>
      ⟨add_nonneg (hH τ i j).1 (hG τ i j).1,add_le_add (hH τ i j).2 (hG τ i j).2⟩,?_⟩
    intro π
    rw [ht,net_add,show net u G π =
        pool u (shifted F σ π) - pool u (shifted F (σ * swap a b) π) by
      rw [net,score_eq,reverse_eq _ hab]]
    ring

end Bulk.Ewens
