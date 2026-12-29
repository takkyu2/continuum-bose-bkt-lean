module

public import Bulk.NetDefs

/-! # Pin sets distributed evenly on a sparse set of sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


variable {r : ℕ}

def Pack (G : Network ι V b m) (S : Finset Point) (r : ℕ) (T : Finset ι) : Prop :=
  ∀ φ : V → ℝ, ∑ i ∈ T, φ (G.tail i) = r * ∑ z ∈ S, φ (G.root z)

lemma Pack.card_real (ht : Pack G S r T) : (T.card : ℝ) = r * (S.card:ℝ) := by
  simpa using ht (fun _ => (1:ℝ))

lemma Pack.card (ht : Pack G S r T) : T.card = r * S.card := by exact_mod_cast ht.card_real

lemma pack_one (G : Network ι V b m) (h : G.primary 0 x) (i : Slot m) :
    Pack G {x} 1 {G.label x i} := by
  intro φ
  simp [G.source x h]

lemma label_inj (h : ∀ z ∈ S, G.primary 0 z) :
    Function.Injective (fun p : S × Slot m => G.label p.1.val p.2) := by
  intro p q he
  have h1 := G.inj _ (h _ p.1.property) _ (h _ q.1.property) _ _ he
  exact Prod.ext (Subtype.ext h1.1) h1.2

def selection (G : Network ι V b m) (S : Finset Point) (f : S × Fin r → Slot m) : Finset ι :=
  Finset.univ.image fun p => G.label p.1.val (f p)

lemma select_pack (h : ∀ z ∈ S, G.primary 0 z) {f : S × Fin r → Slot m}
    (hf : ∀ i j, f i = f j → i.2 = j.2) :
    Pack G S r (selection G S f) := by
  have hin : Function.Injective (fun p : S × Fin r => G.label p.1.val (f p)) := by
    intro i j he
    have he' := G.inj _ (h _ i.1.property) _ (h _ j.1.property) _ _ he
    exact Prod.ext (Subtype.ext he'.1) (hf _ _ he'.2)
  intro φ
  rw [selection,Finset.sum_image hin.injOn,Fintype.sum_prod_type,Finset.mul_sum,
    ← Finset.sum_coe_sort S (fun z => (r:ℝ) * φ (G.root z))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [G.source _ (h _ i.property)]

lemma exists_pack (h : ∀ z ∈ S, G.primary 0 z) (hr : r ≤ 4*m) :
    ∃ T, Pack G S r T := by
  let f := fun i : S × Fin r => ((0 : Fin 8),Fin.castLE hr i.2)
  exact ⟨selection G S f,select_pack h (by intro i j he; exact Fin.ext (congrArg
    (fun p : Slot m => p.2.val) he))⟩

def Rare (G : Network ι V b m) (S : Finset Point) (p : ℝ) (E : Finset ι) : Prop :=
  ∀ A ⊆ S, Spaced b A → ∀ r : ℕ, 1 ≤ r → r ≤ 8 → ∀ T, Pack G A r T →
    avg G.weight (avoid E T) ≤ p^T.card

lemma avoid_chance (G : Network ι V b m) (E T : Finset ι) :
    avg G.weight (avoid E T) =
    chance G.weight (fun π => Disjoint T (active π E)) := by
  unfold chance
  congr 1
  ext π
  unfold mark avoid
  split_ifs <;> rfl

lemma Rare.single (h : Rare G S p E) (hs : x ∈ S) (hx : G.primary 0 x) (i : Slot m) :
    chance G.weight (fun π => G.label x i ∉ active π E) ≤ p := by
  have he := h {x} (Finset.singleton_subset_iff.mpr hs) (spaced_single _ _)
    1 le_rfl (by decide) _ (pack_one G hx i)
  simpa [avoid_chance] using he

end Bulk.Net
