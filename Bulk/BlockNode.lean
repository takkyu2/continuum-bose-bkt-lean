module

public import Bulk.BlockCube

/-! # A nested cubic subdivision in integer coordinates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



variable {b : ℕ}

def step (d : Axis) : Point := atLine d 1 0 0

def child (x : Point) (i : Cell b) : Point :=
  (b*x.1+i.1.val,b*x.2.1+i.2.1.val,b*x.2.2+i.2.2.val)

def Node (b : ℕ) (x : Point) := Finset.univ.image (child (b := b) x)

lemma child_inj (x : Point) : Function.Injective (child (b := b) x) := by
  rintro ⟨r,t,u⟩ ⟨r',t',u'⟩
  simp [child,Fin.ext_iff]

lemma digit_eq {x y : ℕ} {i j : Fin b} (h : b*x+i.val=b*y+j.val) : x = y := by
  have hh (x y : ℕ) (i j : Fin b) (e : x < y) : b*x+i.val < b*y+j.val := by
    have h' := Nat.mul_le_mul_left b e
    rw [Nat.mul_succ] at h'
    omega
  rcases lt_trichotomy x y with e|e|e
  · exact ((hh _ _ _ _ e).ne h).elim
  · exact e
  · exact ((hh _ _ _ _ e).ne h.symm).elim

lemma parent_eq {x y : Point} {i j : Cell b} (h : child x i = child y j) : x = y := by
  simp only [child,Prod.mk.injEq] at h
  exact Prod.ext (digit_eq h.1) (Prod.ext (digit_eq h.2.1) (digit_eq h.2.2))

lemma node_unique {x y z : Point} (h : z ∈ Node b x) (g : z ∈ Node b y) : x = y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp g
  exact parent_eq e.symm

lemma child_node (x : Point) (i : Cell b) : child x i ∈ Node b x :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

@[simp] lemma cell_card (b : ℕ) : Fintype.card (Cell b) = b^3 := by
  simp [Cell,Tri,pow_succ,← mul_assoc]

@[simp] lemma node_card (b : ℕ) (x : Point) : (Node b x).card = b^3 := by
  rw [Node,Finset.card_image_of_injective _ (child_inj x),Finset.card_univ,cell_card]

lemma axis_add (x : Point) (d : Axis) {r s t u : Fin b} (h : r.val + 1 = s.val) :
    child x (atLine d r t u) + step d = child x (atLine d s t u) := by
  cases d <;> ext <;> simp [child,step,atLine,add_assoc,h]

lemma child_cross (x : Point) (d : Axis) {r s t u : Fin b}
    (hr : r.val + 1 = b) (hs : s.val = 0) :
    child x (atLine d r t u) + step d = child (x+step d) (atLine d s t u) := by
  cases d <;> ext <;> simp [child,step,atLine,add_assoc,hr,hs,Nat.mul_succ]

def descend (b : ℕ) : ℕ → Point → Finset Point
  | 0, x => {x}
  | j+1, x => (Node b x).biUnion (descend b j)

@[simp] lemma descend_zero (b : ℕ) (x : Point) : descend b 0 x = {x} := rfl
lemma descend_succ (b j : ℕ) (x : Point) :
    descend b (j+1) x = (Node b x).biUnion (descend b j) := rfl

lemma descend_unique {x y z : Point} {j : ℕ}
    (h : z ∈ descend b j x) (g : z ∈ descend b j y) : x = y := by
  induction j generalizing x y with
  | zero => simp at h g; exact h.symm.trans g
  | succ j ih =>
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,hq,hu⟩ := Finset.mem_biUnion.mp g
    exact node_unique hp (ih ht hu ▸ hq)

lemma descend_disjoint (b j : ℕ) {x y : Point} (hne : x ≠ y) :
    Disjoint (descend b j x) (descend b j y) :=
  Finset.disjoint_left.mpr fun _ h g => hne (descend_unique h g)

end Bulk.Block
