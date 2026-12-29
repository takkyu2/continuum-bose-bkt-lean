module

public import Bulk.NetVariation

/-! # From an observation window to the active mean on the whole cube -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {ε : ℝ} {φ : V → ℝ} {g : ι → ℝ}

lemma vertex_pane (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point)
    (k : ℕ) (y : Point) (φ : V → ℝ) (c : ℝ) :
    |(∑ i ∈ pane G R j x k y, φ (G.tail i)) - (pane G R j x k y).card * c| ≤
      (32*m:ℝ) * ∑ z ∈ room G R j x k y, |φ (G.root z) - c| := by
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold pane
  rw [← debit_sum (fun _ h => room_good h) R (fun i => |φ (G.tail i) - c|),Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hz' := room_good hz
  have he : (32*m:ℝ) * |φ (G.root z) - c| = ∑ _i : Slot m, |φ (G.root z) - c| := by
    rw [Finset.sum_const,Finset.card_univ,slot_card,nsmul_eq_mul];push_cast; rfl
  rw [debit,ite_eq_left hz',he]
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp [G.source z hz']

lemma pane_mean (hb : Wide b a) (he : 0 ≤ ε) (hs : Scale b m a P.card k ε)
    (hv : variation G.tail G.ref R φ ≤ 4 * P.card) (hd : discrepancy G.tail R g φ ≤ P.card)
    (j : ℕ) (x y : Point) :
    |(∑ i ∈ pane G R j x k y, g i) -
        (pane G R j x k y).card * Block.field b (tree G R) (φ ∘ G.root) j x| ≤
      2 * ε * cap b m k := by
  have h1 := discrepancy_mean hb he hs hd j x y
  have h2 := (vertex_pane G R j x k y φ _).trans
    (mul_le_mul_of_nonneg_left (variation_mean hb he hs hv j x y) (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by unfold cap;ring)))

def sliceError (j : ℕ) (ε : ℝ) := 4 * boost j * ε

lemma ratio_error {u v w z c L M t δ : ℝ}
    (hL : 0 ≤ L) (ht : 1 ≤ t) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hv : 0 < v)
    (h1 : u ≤ L) (h2 : M ≤ t*v)
    (hz : |z-u*c| ≤ 2*δ*L) (hw : |w-v*c| ≤ 2*δ*M) :
    z ≤ u / v * w + 4*t*δ*L := by
  have hk : v*c - w ≤ 2*δ*(t*v) :=
    (show v*c-w ≤ 2*δ*M by linarith [(abs_le.mp hw).1]).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h3 : c ≤ w/v + 2*t*δ := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hv]
    linarith
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith [(abs_le.mp hz).2, mul_le_mul_of_nonneg_left h3 hu,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ t*δ by have := zero_le_one.trans ht; positivity),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hδ hL)]

end Bulk.Net
