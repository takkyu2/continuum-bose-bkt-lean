module

public import Bulk.TurnGas
public import Bulk.TurnDensity

/-! # Only the capped list of neighboring starts can obstruct a middle row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn

open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}

open Prune

def fee (X : Par) (H : ℝ) (I : Finset (Fin n)) (A : Fin n → Space) (i k : Fin n) :=
  if i ∈ I ∧ k ∈ I ∧ torusNorm X.L (A i - A k) ≤ 50*X.s then loss H X.r₀ else 0

lemma fee_symm (H : ℝ) (I : Finset (Fin n)) (A : Fin n → Space) (i k : Fin n) :
    fee X H I A i k = fee X H I A k i := by
  simp only [fee,Choice.torusNorm_sub_comm X.L (A i) (A k)]
  congr 1
  exact propext (by tauto)

lemma Room.sum_fee (hr : Room X H) (h : Good X H j)
    (he : OutsideOK X σ G A B y ω) (i : Fin n) :
    ∑ k, fee X H (G \ T) A i k ≤ 2*(fraction X / 8) := by
  let S := Finset.univ.filter fun k =>
    i ∈ G \ T ∧ k ∈ G \ T ∧ torusNorm X.L (A i - A k) ≤ 50*X.s
  have hc : S.card ≤ X.K := by
    by_cases hi : i ∈ G \ T
    · have hb := ((he.2.1 i (Finset.mem_sdiff.mp hi).1).1).1
      refine le_trans (Finset.card_le_card ?_) hb
      intro k hk
      obtain ⟨_,_,ha,hb⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨he.1 (Finset.mem_sdiff.mp ha).1,hb⟩
    · simp [S,hi]
  unfold fee
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hr.loss_nn h)).trans hr.cost

lemma Room.row_cost (hr : Room X H) (h : Good X H j)
    (i : Fin n) (x : Space) (hx : x ∈ zone X.s (G \ T) A i) (k : Fin n) :
    let M := active (G \ T) X.L X.r₀ (law X G T A B y ω) (lintegral_law_le h.toScales)
    (M.μ k).real (zone X.s (G \ T) A k \ M.safe i x k) ≤ fee X H (G \ T) A i k := by
  dsimp only
  rw [active_mu,active_safe]
  unfold fee
  by_cases hi : i ∈ G \ T
  swap
  · simp [hi]
  by_cases hk : k ∈ G \ T
  swap
  · simp [hk]
  simp only [hi,hk, true_and,ite_true, zone] at hx ⊢
  by_cases hn : torusNorm X.L (A i - A k) ≤ 50*X.s
  · rw [if_pos hn,measureReal_def]
    have ht := hr.charge (G := G) (B := B) (T := T) (y := y) (ω := ω) (A := A) h k x
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rwa [ENNReal.toReal_ofReal (hr.loss_nn h)] at h'
  · rw [if_neg hn]
    have hz : ({z : Space | ‖z - A k‖ ≤ 6*X.s} \ {z | X.r₀ < torusNorm X.L (x-z)}) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun z hz => hn (hr.near hx hz.1 (le_of_not_gt hz.2))
    simp [hz]

lemma gas_small (h : Good X H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (hr : Room X H) :
    Table.Small (gas h hU σ S₁ S₂ A B y ω) (fraction X / 8) := by
  constructor
  · rw [show 8 * (fraction X / 8) = fraction X by ring]
    exact matrix_bound h hU
  intro π hπ
  have ht : OutsideOK X σ G A (B ∘ π) y ω := by
    change weight X U σ G S₁ S₂ A (B ∘ π) y ω ≠ 0 at hπ
    unfold weight at hπ
    split at hπ
    · rename_i he;exact he.1
    · exact absurd rfl hπ
  refine ⟨fee X H (G \ (S₁ ∪ S₂)) A,fun i k => ?_,fee_symm _ _ _,hr.sum_fee h ht,?_⟩
  · unfold fee; split;exact hr.loss_nn h;exact le_rfl
  exact fun i x hx k => hr.row_cost (B := B ∘ π) (G := G) (T := S₁ ∪ S₂) (y := y) (ω := ω)
    (A := A) h i x hx k

end Bulk.Turn
