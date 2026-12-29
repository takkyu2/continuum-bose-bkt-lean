module

public import Bulk.NetWires

/-! # Transferring squared variation to nearest-neighbor site costs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


def edgeCost (G : Network ι V b m) (φ : V → ℝ) (i : ι) :=
  (φ (G.tail i) - φ (G.tail (G.ref i)))^2

def usage (G : Network ι V b m) (R : Finset ι) (φ : V → ℝ) (x : Point) :=
  (4 / (m:ℝ)) * debit G R (edgeCost G φ) x

lemma usage_nn (G : Network ι V b m) (R : Finset ι) (φ : V → ℝ) (z : Point) :
    0 ≤ usage G R φ z :=
  mul_nonneg (by positivity) (debit_nn _ _ (fun _ => sq_nonneg _) _)

lemma usage_total (G : Network ι V b m) (R : Finset ι) (φ : V → ℝ) (j : ℕ) (x : Point) :
    total b (usage G R φ) j x ≤ (4/m:ℝ) * variation G.tail G.ref R φ := by
  unfold total usage
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (debit_bound G R
    (u := edgeCost G φ) (fun _ => sq_nonneg _) _) (by positivity)

lemma active_thick (G : Network ι V b m) (R : Finset ι) (x : Point) {g : SetNo}
    (hg : 2 * (missing G R x g).card < m) {B : Finset (Port m)} (hB : m ≤ B.card) :
    m ≤ 2 * (B.filter (fun i => G.label x (g,i) ∈ R)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := B) (fun i => G.label x (g,i) ∈ R)
  have hh : (B.filter fun i => G.label x (g,i) ∉ R) ⊆ missing G R x g :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have := Finset.card_le_card hh
  omega

lemma at_vertex (G : Network ι V b m) (R : Finset ι) (x : Point) {g : SetNo}
    (hx : G.primary 0 x) (hg : 2 * (missing G R x g).card < m) (v : V)
    (hv : m ≤ (Finset.univ.filter fun i : Port m => G.tail (G.ref (G.label x (g,i))) = v).card)
    (φ : V → ℝ) :
    (m:ℝ) * (φ (G.root x) - φ v)^2 ≤ 2 * debit G R (edgeCost G φ) x := by
  let B := Finset.univ.filter fun i : Port m => G.tail (G.ref (G.label x (g,i))) = v
  let C := B.filter fun i => G.label x (g,i) ∈ R
  have hh : (m:ℝ) ≤ 2 * C.card := by exact_mod_cast active_thick G R x hg hv
  let H (p : Slot m) := if G.label x p ∈ R then edgeCost G φ (G.label x p) else 0
  have hf (i : Port m) (hi : i ∈ C) : H (g,i) = (φ (G.root x) - φ v)^2 := by
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    simp only [H,ite_eq_left hr,edgeCost,G.source x hx,(Finset.mem_filter.mp hi).2]
  have hl : ∑ i ∈ C, H (g,i) ≤ debit G R (edgeCost G φ) x := by
    rw [debit,ite_eq_left hx]
    rw [← Finset.sum_image (g := fun i => (g,i)) (f := H) (by intro i _ j _ e; exact congrArg Prod.snd e)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => by unfold H edgeCost; split <;> positivity
  rw [Finset.sum_congr rfl hf,Finset.sum_const,nsmul_eq_mul] at hl
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl (by norm_num))

lemma usage_local (G : Network ι V b m) (R : Finset ι) (φ : V → ℝ) :
    Local (tree G R 0) (φ ∘ G.root) (usage G R φ) := by
  intro z d hx hy
  obtain ⟨g,hg⟩ := block_intact hx
  obtain ⟨h,hh⟩ := block_intact hy
  have hx' := tree_sub G R _ _ hx
  have hy' := tree_sub G R _ _ hy
  obtain ⟨v,h1,h2⟩ := G.bridge z d hx' hy' g h
  have h3 := at_vertex G R z hx' hg v h1 φ
  have h4 := at_vertex G R _ hy' hh v h2 φ
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr G.pos
  simp only [Function.comp_apply,usage,div_mul_eq_mul_div,← add_div]
  rw [le_div_iff₀ hm]
  have he := two_step (φ (G.root z)) (φ v) (φ (G.root (z+step d)))
  linarith [mul_le_mul_of_nonneg_left he hm.le]

end Bulk.Net
