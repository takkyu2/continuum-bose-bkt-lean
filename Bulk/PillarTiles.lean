module

public import Bulk.BlockWindow

/-! # A finite cube as a product of tile indices and internal coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def origin (p : Cell K) : Point := child 0 p
def tile (p : Cell K) (i : Cell R) : Point := child (origin p) i
def grid (K R : ℕ) := univ.image (fun x : Cell K × Cell R => tile x.1 x.2)

lemma tile_inj (K R : ℕ) : Function.Injective fun x : Cell K × Cell R => tile x.1 x.2 := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have he : child (origin p) i = child (origin q) j := h
  have hq : p = q := child_inj _ (parent_eq he)
  subst q
  exact Prod.ext rfl (child_inj _ he)

lemma tile_mem (p : Cell K) (i : Cell R) : tile p i ∈ grid K R :=
  mem_image.mpr ⟨(p,i),mem_univ _,rfl⟩

lemma grid_card (K R : ℕ) : (grid K R).card = K^3*R^3 := by
  rw [grid,card_image_of_injective _ (tile_inj K R),card_univ]
  simp [Cell,Tri];ring

lemma sum_tiles {E : Type*} [AddCommMonoid E] (F : Point → E) :
    ∑ x ∈ grid K R, F x = ∑ p : Cell K, ∑ i : Cell R, F (tile p i) := by
  rw [grid,sum_image (tile_inj _ _).injOn,Fintype.sum_prod_type]

lemma digit_lt (i : Fin K) (r : Fin R) : R*i.val + r.val < K*R := by
  rw [mul_comm K]
  have h := Nat.mul_le_mul_left R i.isLt
  rw [Nat.mul_succ] at h
  omega

lemma desc_grid (h : K*R = b^j) : descend b j 0 = grid K R := by
  have he : (descend b j 0).card = (grid K R).card := by
    rw [grid_card,← mul_pow,h,descend_card,← pow_mul,← pow_mul,mul_comm]
  let S := univ.image (origin (K:=K*R))
  have hc : S.card = (grid K R).card := by
    rw [grid_card,show S = Node (K*R) 0 by rfl,Node,card_image_of_injective _ (child_inj _)]
    simp [Cell,Tri];ring
  have ht : grid K R ⊆ S := by
    intro y hy
    obtain ⟨⟨⟨i,t,u⟩,⟨r,v,w⟩⟩,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(⟨_,digit_lt i r⟩,⟨_,digit_lt t v⟩,⟨_,digit_lt u w⟩),mem_univ _,?_⟩
    simp [tile,origin,child]
  rw [eq_of_subset_of_card_le ht hc.le]
  refine eq_of_subset_of_card_le ?_ (hc.trans he.symm).le
  intro x hx
  have h' := descend_bound hx
  simp only [Prod.fst_zero,Prod.snd_zero,zero_add,mul_one,← h] at h'
  refine mem_image.mpr ⟨(⟨_,h'.1⟩,⟨_,h'.2.1⟩,⟨_,h'.2.2⟩),mem_univ _,?_⟩
  simp [origin,child]

end Bulk.Pillars
