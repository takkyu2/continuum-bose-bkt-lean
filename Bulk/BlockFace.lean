module

public import Bulk.BlockEscape

/-! # Energy for changing a coordinate in a product average -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open scoped BigOperators

variable {b : ℕ} {A : Finset (Cell b)} {f D : Cell b → ℝ} {R S T U : Finset (Fin b)}

def Big (S : Finset (Fin b)) := 0 < b ∧ b ≤ 2 * S.card

lemma Big.ne (h : Big S) : S.Nonempty := Finset.card_pos.mp (by unfold Big at h; omega)

lemma Solid.big (ha : Solid A) (hb : 24 ≤ b) : Big (free A) := by
  have := ha.free_card
  unfold Big; omega

lemma Solid.shared {C : Finset (Cell b)} (ha : Solid A) (hc : Solid C) (hb : 24 ≤ b) :
    Big (free A ∩ free C) := by
  have := ha.joint hc
  unfold Big; omega

lemma column_bound (d : Axis) (ht : Big T) (hu : Big U) (hd : ∀ i, 0 ≤ D i)
    {F G : Fin b → Fin b → ℝ}
    (h : ∀ t ∈ T, ∀ u ∈ U, (F t u - G t u)^2 ≤ 2 * b * ∑ r, D (atLine d r t u)) :
    b * ((𝔼 t ∈ T, 𝔼 u ∈ U, F t u) - 𝔼 t ∈ T, 𝔼 u ∈ U, G t u)^2 ≤ 8 * ∑ i, D i := by
  have ht' : (0:ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ht.ne)
  have hu' : (0:ℝ) < U.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hu.ne)
  have hb : (b:ℝ)^2 ≤ 4 * T.card * U.card := by
    have h1 : (b:ℝ) ≤ 2 * T.card := by exact_mod_cast ht.2
    have h2 : (b:ℝ) ≤ 2 * U.card := by exact_mod_cast hu.2
    nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)]
  have hs : (∑ t ∈ T, ∑ u ∈ U, ∑ r, D (atLine d r t u)) ≤ ∑ i, D i := by
    rw [← line_sum d]
    exact (Finset.sum_le_sum fun _ _ => Finset.sum_le_univ_sum_of_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => hd _)).trans
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hd _))
  rw [two_expect_sub]
  refine le_trans (mul_le_mul_of_nonneg_left ((two_expect_sq ht.ne hu.ne
    (fun t u => F t u - G t u)).trans (Finset.expect_le_expect fun t h1 =>
      Finset.expect_le_expect fun u h2 => h t h1 u h2)) (Nat.cast_nonneg b)) ?_
  simp only [Finset.expect_eq_sum_div_card,← Finset.mul_sum,← Finset.sum_div]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (b:ℝ)),
    mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg (s := Finset.univ) fun i _ => hd i)]

lemma Regular.change (h : Regular A f D) (hd : ∀ i, 0 ≤ D i)
    (d : Axis) (hr : R.Nonempty) (hs : S.Nonempty) (ht : Big T) (hu : Big U)
    (hi : T ⊆ free A) :
    b * (boxMean f d R T U - boxMean f d S T U)^2 ≤ 8 * ∑ i, D i := by
  refine column_bound d ht hu hd fun t htt u _ => ?_
  refine expect_gap hr hs fun r _ s _ => ?_
  exact h.along hd d r s t u fun _ => free_line _ (Or.inr (Or.inl (hi htt)))

def faceMean (f : Cell b → ℝ) (d : Axis) (r : Fin b) (S : Finset (Fin b)) :=
  𝔼 t ∈ S, 𝔼 u ∈ S, f (atLine d r t u)

lemma Regular.face (h : Regular A f D) (hd : ∀ i, 0 ≤ D i) (ha : Solid A) (hb : 24 ≤ b)
    (d : Axis) (r : Fin b) (hs : Big S) (hi : S ⊆ free A) :
    b * (center A f - faceMean f d r S)^2 ≤ 72 * ∑ i, D i := by
  let G := free A
  have hg : Big G := ha.big hb
  have h1 := h.change hd d.next hg.ne hs.ne hg hg (Finset.Subset.refl G)
  have h2 := h.change hd d.next.next hg.ne hs.ne hg hs (Finset.Subset.refl G)
  have h3 := h.change hd d hg.ne (Finset.singleton_nonempty r) hs hs hi
  rw [box_turn,box_turn] at h1
  simp only [box_turn] at h2
  rw [← box_center d]
  rw [show faceMean f d r S = boxMean f d {r} S S by simp [faceMean,boxMean]]
  have he := mul_le_mul_of_nonneg_left
    (three_step (boxMean f d G G G) (boxMean f d G S G)
      (boxMean f d G S S) (boxMean f d {r} S S)) (Nat.cast_nonneg b : (0:ℝ) ≤ _)
  change (b:ℝ) * (boxMean f d G G G - boxMean f d {r} S S)^2 ≤ _
  linarith

end Bulk.Block
