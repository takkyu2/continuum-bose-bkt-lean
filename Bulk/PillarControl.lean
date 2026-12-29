module

public import Bulk.PillarScale
public import Bulk.NetParameters

/-! # Maintaining a common field across a large connected family of boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net

open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T B : Finset ι} {x y : Point} {j k l K F r : ℕ}
    {S A C : Finset Point} {p q a w : ℝ} {φ : V → ℝ}

structure Guard (b m K j l F : ℕ) (a p q w : ℝ) : Prop where
  budget : Budget b m a p q K
  price : 9*q ≤ p^4
  tiny : q ≤ 1/65536
  top : vol b l * q^(2^j) ≤ q
  cost : w * (4/m) * (72*(F:ℝ)) ≤ a^j * q^2
  fit : Scale b m a F j q
  weight : 0 ≤ w
  big : 2^j ≤ F

abbrev Hub (G : Network ι V b m) (j l : ℕ) (C : Finset Point) (w : ℝ) :=
  Pillars.Stable (G.primary j) (descend b l 0) C w

def reserveAll (G : Network ι V b m) (j : ℕ) (C : Finset Point) (p : ℝ) (P : Finset ι) :=
  ∀ z ∈ C, Rare G (sites G j z) p P

def outage (G : Network ι V b m) (j : ℕ) (C : Finset Point) (R : Finset ι) :=
  mark (∃ z ∈ C, ¬tree G R j z)

lemma Guard.reliable (h : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hr : reserveAll G j C p P) :
    avg G.weight (fun π => outage G j C (active π P)) ≤ q := by
  refine le_trans (G.unit.union_est (s := C)
    (fun z => Lost b G.primary (broken G P) j z) ?_) ?_
  · rintro π ⟨z,hz,he⟩
    exact ⟨z,hz,hc.2.2.1 z hz,he⟩
  have hb := h.budget
  refine (Finset.sum_le_sum (g := fun _ => q^(2^j)) fun z hz =>
    ((hr z hz).defects (fun _ he => site_primary he)).drop G.unit hb.bpos
      (by have := hb.ppos;positivity) hb.fault (Finset.Subset.refl (sites G j z))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb.qpos.le _)) h.top
  rw [← cast_size b l 0]
  exact_mod_cast Finset.card_le_card hc.1

lemma Guard.field_sq (h : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hok : ∀ z ∈ C, tree G R j z)
    (hv : variation G.tail G.ref R φ ≤ 72 * F) :
    (Block.field b (tree G R) (φ ∘ G.root) j x -
      Block.field b (tree G R) (φ ∘ G.root) j y)^2 ≤ q^2 := by
  have hb := h.budget.wide
  have hi : 240 ≤ (b:ℝ) * a⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hb.pos]
    linarith [hb.width,hb.growth]
  have hn := usage_nn G R φ
  have hco := (tree_thick G R).coarse hb.size hi hn (usage_local G R φ) j
  have ha := hb.pos
  refine le_trans (hc.2.2.2 _ (fun z => (a⁻¹)^j * total b (usage G R φ) j z)
    (fun z => mul_nonneg (by positivity) (total_nn hn _ _ _))
    (fun z d hz he => hco z d (hok z hz) (hok _ he)) _ hx _ hy) ?_
  rw [← Finset.mul_sum]
  unfold total
  rw [← sum_split]
  have hc' := (usage_total G R φ (l+j) 0).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc' (by positivity)) h.weight) ?_
  rw [inv_pow,inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans (h.cost.trans (le_of_eq (by ring)))

lemma Guard.focus_shift (h : Guard b m K j l F a p q w) (hc : Hub G j l C w)
    (hx : x ∈ C) (hy : y ∈ C) (hv : variation G.tail G.ref R φ ≤ 72 * F) :
    focus G R j y φ ≤ focus G R j x φ + (q + outage G j C R) := by
  by_cases he : ∃ z ∈ C, ¬tree G R j z
  · rw [outage,mark_true he]
    unfold focus
    exact (clamp_mem _).2.trans (by
      exact le_add_of_nonneg_of_le (clamp_mem _).1 (le_add_of_nonneg_left h.budget.qpos.le))
  push Not at he
  have ht : (focus G R j y φ - focus G R j x φ)^2 ≤ q^2 :=
    (clamp_sq _ _).trans (h.field_sq hc hy hx he hv)
  linarith [le_of_sq_le_sq ht h.budget.qpos.le,
    show 0 ≤ outage G j C R from mark_nn _]

end Bulk.Net
