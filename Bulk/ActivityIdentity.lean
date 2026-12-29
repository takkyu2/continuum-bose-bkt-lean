module

public import Bulk.ActivityInsert

/-! # The signed vertex recursion computes exactly the edge expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

open Prune

lemma bare_sum (U V : Finset ι) (q : ℝ) (hq : 0 < q) :
    (∑ D ∈ U.powerset, (∏ _ ∈ D, -(1-q)) * (if V ⊆ U \ D then 1 else 0 : ℝ)) =
      q^U.card * (if V ⊆ U then (q^V.card)⁻¹ else 0) := by
  by_cases hv : V ⊆ U
  · simp only [if_pos hv,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    have he : U.powerset.filter (fun D => V ⊆ U \ D) = (U \ V).powerset := by
      ext D; simp [Finset.subset_iff]; grind
    rw [he,← Finset.prod_one_add]
    simp only [show 1 + -(1-q) = q by ring, Finset.prod_const,Finset.card_sdiff_of_subset hv]
    apply (eq_mul_inv_iff_mul_eq₀ (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel (Finset.card_le_card hv)]
  have he (D) : ¬ V ⊆ U \ D := fun h => hv (h.trans Finset.sdiff_subset)
  simp [hv,he]

variable (M : Net ι Ω)

def Net.coeff (F : Finset (Sym2 ι)) :=
  (-1:ℝ) ^ F.card * ∫ x, ∏ e ∈ F, M.d e x ∂Measure.pi M.μ

lemma Net.expand (U : Finset ι) :
    M.Z 1 U = ∑ F ∈ M.G.edgeFinset.powerset,
      M.coeff F * (if touched F ⊆ U then 1 else 0) := by
  have he (x : ι → Ω) : M.density 1 U x =
      ∑ F ∈ (M.inside U).powerset, (-1) ^ F.card * ∏ e ∈ F, M.d e x := by
    simp only [Net.density,Pi.one_apply,Finset.prod_const_one,one_mul,sub_eq_add_neg]
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun F _ => Finset.prod_neg _
  unfold Z
  simp_rw [he]
  rw [integral_finsetSum _ (fun F _ => (integrable_prod_edges M.μ M.dm M.dr F).const_mul _)]
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter,inside_powerset]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

lemma Net.identity (q : ℝ) (hq : 0 < q) (U : Finset ι) :
    M.R q 1 U = q^U.card * expansionWeight M.μ M.G M.d q U := by
  unfold R poly expansionWeight
  simp_rw [M.expand,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  let V := touched F
  have hb := congrArg (M.coeff F * ·) (bare_sum U V q hq)
  rw [Finset.mul_sum] at hb
  refine Eq.trans (Finset.sum_congr rfl fun D _ => mul_left_comm _ _ _) (hb.trans ?_)
  unfold Net.coeff
  dsimp only [V]
  split_ifs <;> ring

end Bulk.Activity
