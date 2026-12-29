module

public import Bulk.EwensGlobal

/-! # One bounded comparison for the joint law and its compensating pair statistic -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

def target (c : ℝ) (F : RelationTest J) (π : Perm ι) :=
  Fintype.card ι * expectation (flat ι) F π + weight J / c * total π

def limit (c : ℝ) (F : RelationTest J) :=
  reference F + weight J * c + weight J / c / 2

lemma weight_nn (J : Type) [Fintype J] : 0 ≤ weight J := sq_nonneg _

lemma target_nn [Nonempty ι] {F : RelationTest J} (hF : Bounded F) (hc : 0 < c) (π : Perm ι) :
    0 ≤ target c F π := by
  have h : 0 ≤ expectation (flat ι) F π :=
    (iid_unit J (flat_unit _)).nonneg (fun _ => (hF _).1)
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h)
    (mul_nonneg (div_nonneg (weight_nn _) hc.le) (total_nn π))

lemma limit_nn {F : RelationTest J} (hF : Bounded F) (hc : 0 < c) : 0 ≤ limit c F :=
  add_nonneg (add_nonneg (ref_mem hF).1 (mul_nonneg (weight_nn _) hc.le))
    (div_nonneg (div_nonneg (weight_nn _) hc.le) (by norm_num))

lemma charge [Nonempty ι] (u : ι → V) {F : RelationTest J} (hF : Bounded F) (hc : 0 < c)
    {K : ℝ} {H : Action ι} (hH : Within H K)
    (hs : ∀ π, pool u (observe F π) ≤ Fintype.card ι * reference F +
        (Fintype.card J:ℝ)^2 * Fintype.card V + net u H π) :
    ∃ G : Action ι, Within G (K + weight J / c / 2) ∧ ∀ π,
      target c F π ≤ Fintype.card ι * limit c F +
        (weight J + weight J / c / 2) * Fintype.card V + net u G π := by
  have hb : 0 ≤ weight J / c / 2 := div_nonneg (div_nonneg (weight_nn _) hc.le) (by norm_num)
  refine ⟨fun π i j => H π i j + weight J / c / 2 * hit π i j,?_,?_⟩
  · intro π i j
    exact ⟨add_nonneg (hH π i j).1 (mul_nonneg hb (hit_mem _ _ _).1),
      add_le_add (hH π i j).2 (mul_le_of_le_one_right hb (hit_mem _ _ _).2)⟩
  intro π
  rw [net_add,net_scale,target,limit]
  have h1 := spread u hF π hc
  have h2 : pool u (observe F π) ≤ Fintype.card ι * reference F +
    weight J * Fintype.card V + net u H π := hs π
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (price u π) hb]

lemma normalize [Nonempty ι] (u : ι → V) {F : RelationTest J} (hF : Bounded F) (hc : 0 < c)
    {K : ℝ} {H : Action ι} (hH : Within H K)
    (hs : ∀ π, pool u (observe F π) ≤ Fintype.card ι * reference F +
        (Fintype.card J:ℝ)^2 * Fintype.card V + net u H π)
    (hm : 0 < M) (hk : K + weight J / c / 2 ≤ M) (hw : weight J + weight J / c / 2 ≤ M) :
    ∃ G : Action ι, Within G 1 ∧ ∀ π,
      M⁻¹ * target c F π + Half.reverseScore u G π ≤
      M⁻¹ * (Fintype.card ι * limit c F) + Fintype.card V + Half.score u G π := by
  obtain ⟨G,hG,hg⟩ := charge u hF hc hH hs
  refine ⟨fun π i j => M⁻¹ * G π i j,fun π i j => ⟨mul_nonneg (by positivity) (hG π i j).1,
    (inv_mul_le_iff₀ hm).mpr (by rw [mul_one];exact (hG π i j).2.trans hk)⟩,?_⟩
  intro π
  have ht := (hg π).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _))) le_rfl)
  have he := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hm.le)
  rw [mul_add,mul_add,← mul_assoc M⁻¹ M,inv_mul_cancel₀ hm.ne',one_mul,← net_scale] at he
  rw [net] at he
  linarith only [he]

end Bulk.Ewens
