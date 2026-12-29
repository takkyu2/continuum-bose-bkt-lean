module

public import Bulk.EwensPath

/-! # A reference law for the whole sampled partition in a single class -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open Half (pick)

lemma missed (u : ι → V) {F : RelationTest J} (hF : Bounded F) (π : Perm ι) :
    pool u (observe F π) ≤ pool u (shifted F 1 π) + (Fintype.card J:ℝ)^2 * Fintype.card V := by
  have h (s : J → ι) : observe F π s ≤ shifted F 1 π s + mark (¬ Injective s) := by
    by_cases hs : Injective s
    · rw [start F π hs,mark_false (not_not.mpr hs),add_zero]
    rw [mark_true hs]
    exact (hF _).2.trans (le_add_of_nonneg_left (shifted_mem hF _ _ _).1)
  have h1 (i : ι) : avg (iid J (pick u i)) (observe F π) ≤
      avg (iid J (pick u i)) (shifted F 1 π) + (Fintype.card J:ℝ)^2 * pick u i i := by
    have he := (iid_unit J (pick_unit u i)).mono h
    rw [avg_add] at he
    exact he.trans (add_le_add le_rfl (repeats J (pick_unit u i) (pick_bound u i)))
  have h₂ := sum_le_sum (s:=univ) (fun i _ => h1 i)
  rw [sum_add_distrib,← mul_sum] at h₂
  exact h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Half.diag u) (sq_nonneg _)))

omit [Fintype V] in
lemma end_avg (u : ι → V) {F : RelationTest J} (hF : Bounded F) (π : Perm ι) :
    avg (flat (Perm J)) (fun σ => pool u (shifted F σ π)) ≤ Fintype.card ι * reference F := by
  unfold pool
  rw [avg_sum _ _ (fun i σ => avg (iid J (pick u i)) (shifted F σ π))]
  refine (sum_le_sum (g:=fun _ => reference F) fun i _ => ?_).trans_eq (by simp)
  rw [interchange (flat (Perm J)) (iid J (pick u i)) (fun σ => shifted F σ π)]
  exact (iid_unit J (pick_unit u i)).bound (finish hF π)

theorem pooled (J : Type) [Fintype J] [DecidableEq J] :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (u : ι → V)
      {F : RelationTest J}, Bounded F → ∃ H : Action ι, Within H K ∧ ∀ π,
      pool u (observe F π) ≤ Fintype.card ι * reference F +
        (Fintype.card J:ℝ)^2 * Fintype.card V + net u H π := by
  let K (σ : Perm J) := (path σ).choose
  let w := flat (Perm J)
  have hw : UnitLaw w := flat_unit _
  refine ⟨avg w K,hw.nonneg fun σ => (path σ).choose_spec.1,?_⟩
  intro ι V _ _ _ _ u F hF
  choose H hH ht using fun σ : Perm J => (path σ).choose_spec.2 u hF
  refine ⟨fun π i j => avg w fun σ => H σ π i j,?_,?_⟩
  · intro π i j
    exact ⟨hw.nonneg fun σ => (hH σ π i j).1,hw.mono fun σ => (hH σ π i j).2⟩
  intro π
  rw [net_avg u H]
  have he : pool u (shifted F 1 π) = avg w (fun σ => pool u (shifted F σ π)) +
      avg w (fun σ => net u (H σ) π) := by
    rw [← avg_add]
    simp_rw [fun σ => (ht σ π).symm]
    exact (hw.const _).symm
  have h1 := missed u hF π
  rw [he] at h1
  have h2 : avg w (fun σ => pool u (shifted F σ π)) ≤ Fintype.card ι * reference F := end_avg u hF π
  linarith only [h1,h2]

end Bulk.Ewens
