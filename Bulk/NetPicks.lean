module

public import Bulk.NetPack

/-! # Sampling one missing wire per group without repeated labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


abbrev Pick (m : ℕ) (A : Finset Point) := A × SetNo → Port m

def pick (G : Network ι V b m) (A : Finset Point) (f : Pick m A) :=
  selection G A (fun i => (i.2, f i))

lemma pick_pack (h : ∀ z ∈ A, G.primary 0 z) (f : Pick m A) : Pack G A 8 (pick G A f) :=
  select_pack h (fun _ _ he => congrArg Prod.fst he)

lemma pick_count (G : Network ι V b m) (A : Finset Point) (R : Finset ι) :
    ((m:ℝ)/2)^(8*A.card) * mark (∀ z ∈ A, defect G R z) ≤
      ∑ f : Pick m A, mark (Disjoint (pick G A f) R) := by
  by_cases hh : ∀ z ∈ A, defect G R z
  swap
  · rw [mark_false hh,mul_zero]
    exact Finset.sum_nonneg fun _ _ => mark_nn _
  let U := Fintype.piFinset (fun i : A × SetNo => missing G R i.1.val i.2)
  have h1 : (m/2:ℝ)^(8*A.card) ≤ U.card := by
    rw [show 8*A.card = (Finset.univ : Finset (A × SetNo)).card by simp [SetNo,mul_comm],
      ← Finset.prod_const]
    unfold U
    rw [Fintype.card_piFinset,Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
    intro i _
    rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hh i.1.val i.1.property i.2
  have h2 (f : Pick m A) (hf : f ∈ U) : Disjoint (pick G A f) R := by
    refine Finset.disjoint_left.mpr fun i hi hir => ?_
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf t)).2 hir
  rw [mark_true hh,mul_one]
  refine h1.trans ?_
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := U) fun _ => mark_nn _)
  exact le_of_eq (by rw [Finset.sum_congr rfl
    (g := fun _ => (1:ℝ)) (fun f hf => mark_true (h2 f hf))];simp)

lemma Rare.defects (h : Rare G S p E) (hs : ∀ z ∈ S, G.primary 0 z) :
    Faults G.weight (broken G E) b S ((8*p)^8) := by
  intro A ha hc
  have hp (z) (hz : z ∈ A) := hs z (ha hz)
  have h1 (f : Pick m A) : chance G.weight
      (fun π => Disjoint (pick G A f) (active π E)) ≤ p^(8*A.card) := by
    have ht := pick_pack hp f
    rw [← avoid_chance,← ht.card]
    exact h _ ha hc 8 (by decide) le_rfl _ ht
  have h2 := G.unit.mono (fun π => pick_count G A (active π E))
  rw [avg_left,avg_sum _ Finset.univ (fun f π => mark (Disjoint (pick G A f) (active π E)))] at h2
  have h3 := h2.trans (Finset.sum_le_sum fun f _ => h1 f)
  have hm := G.pos
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < ((m:ℝ)/2)^(8*A.card))).mp (h3.trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have h4 : Fintype.card (Pick m A) = (4*m)^(8*A.card) := by
    simp [Pick,SetNo,Port ,mul_comm]
  rw [h4,← pow_mul]
  push_cast
  rw [← mul_pow,← mul_pow]
  exact le_of_eq (by ring)

end Bulk.Net
