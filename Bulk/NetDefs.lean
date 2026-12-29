module

public import Bulk.BlockTail
public import Bulk.WirePotential

/-! # Thick bundles on an adopted cube of a directed routing network -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical



abbrev SetNo := Fin 8
abbrev Port (m : ℕ) := Fin (4*m)
abbrev Slot (m : ℕ) := SetNo × Port m

@[simp] lemma slot_card (m : ℕ) : Fintype.card (Slot m) = 32*m := by
  simp [Slot,Port,SetNo]; ring

/-- Only wires with prescribed endpoints are singled out. A column of the graph
can include any number of unlabelled inputs and outputs. -/
structure Network (ι V : Type*) [Fintype ι] [DecidableEq ι] (b m : ℕ) where
  primary : Mask
  thin : Thin b primary
  tail : ι → V
  ref : Perm ι
  weight : Perm ι → ℝ
  unit : UnitLaw weight
  uniform : UniformAt tail weight
  fixed : Fixed tail weight ref
  pos : 0 < m
  root : Point → V
  label : Point → Slot m → ι
  source : ∀ z, primary 0 z → ∀ i, tail (label z i) = root z
  inj : ∀ x, primary 0 x → ∀ y, primary 0 y → ∀ i j, label x i = label y j → x = y ∧ i = j
  bridge : ∀ x d, primary 0 x → primary 0 (x+step d) → ∀ g h : SetNo, ∃ v,
    m ≤ (Finset.univ.filter fun i : Port m => tail (ref (label x (g,i))) = v).card ∧
    m ≤ (Finset.univ.filter fun i : Port m => tail (ref (label (x+step d) (h,i))) = v).card

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}

def missing (G : Network ι V b m) (R : Finset ι) (z : Point) (g : SetNo) : Finset (Port m) :=
  Finset.univ.filter fun i => G.label z (g,i) ∉ R

def defect (G : Network ι V b m) (R : Finset ι) (z : Point) : Prop :=
  ∀ g, m ≤ 2 * (missing G R z g).card

def tree (G : Network ι V b m) (R : Finset ι) := prune b G.primary (defect G R)

def retained (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :=
  leaves b (tree G R) j x

def sites (G : Network ι V b m) (j : ℕ) (x : Point) := leaves b G.primary j x

def broken (G : Network ι V b m) (E : Finset ι) (π : Perm ι) := defect G (active π E)

lemma tree_thick (G : Network ι V b m) (R : Finset ι) : Thick b (tree G R) := G.thin.pruned _

lemma tree_sub (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :
    tree G R j x → G.primary j x := prune_sub _ _ _ _ _

lemma retained_sub (G : Network ι V b m) (R : Finset ι) (j : ℕ) (x : Point) :
    retained G R j x ⊆ sites G j x := leaves_mono (tree_sub _ _) _ _ _

lemma defect_rev (G : Network ι V b m) (h : R ⊆ T) (x) (ht : defect G T x) : defect G R x := by
  intro g
  refine (ht g).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mt (fun e => h e) (Finset.mem_filter.mp hi).2⟩

lemma tree_mono (G : Network ι V b m) (h : R ⊆ T) (j : ℕ) (x : Point) :
    tree G R j x → tree G T j x := prune_mono (defect_rev G h) _ _ _ _

lemma retained_mono (G : Network ι V b m) (h : R ⊆ T) (j : ℕ) (x : Point) :
    retained G R j x ⊆ retained G T j x := leaves_mono (tree_mono G h) b j x

lemma site_primary (h : x ∈ sites G j y) : G.primary 0 x := leaf_good h

lemma kept_primary (h : x ∈ retained G R j y) : G.primary 0 x :=
  site_primary (retained_sub G R j y h)

lemma block_intact (h : tree G R 0 x) :
    ∃ g, 2 * (missing G R x g).card < m := by
  simpa [tree,defect] using (show ¬defect G R x from h.2)

end Bulk.Net
