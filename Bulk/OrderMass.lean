module

public import Bulk.OrderGap

/-! # The ranking of block frequencies depends only on the induced partition -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Ewens (flat flat_unit)

def mass [Fintype J] (o : J → ι) (C : ι) := chance (flat J) fun i => o i = C

variable [Fintype J] {o : J → ι} {p : J → V}

lemma mass_eq (o : J → ι) (C : ι) :
    mass o C = ∑ i, (Fintype.card J:ℝ)⁻¹ * mark (o i = C) := rfl

lemma mass_nn (o : J → ι) (C : ι) : 0 ≤ mass o C :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold flat;positivity) (mark_nn _)

lemma mark_sum [Fintype ι] (C : ι) : ∑ D, mark (C = D) = 1 := by simp [mark]

lemma mass_sum [Fintype ι] (o : J → ι) :
    ∑ C, mass o C = (Fintype.card J:ℝ) * (Fintype.card J:ℝ)⁻¹ := by
  simp only [mass_eq]
  rw [sum_comm]
  simp [← mul_sum,mark_sum]

lemma mass_sum_one [Fintype ι] [Nonempty J] (o : J → ι) : ∑ C, mass o C = 1 := by
  rw [mass_sum,mul_inv_cancel₀ (by positivity)]

lemma cell_mass [Fintype ι] (o : J → ι) : Profile (mass o) := by
  apply Profile.finite (mass_nn o)
  rw [mass_sum]
  rcases isEmpty_or_nonempty J with h|h
  · simp
  exact (mul_inv_cancel₀ (by positivity : (Fintype.card J:ℝ) ≠ 0)).le

lemma mass_pos {C : ι} (h : 0 < mass o C) : ∃ i, o i = C := by
  by_contra! hn
  simp [mass_eq,hn] at h

lemma mass_same (h : ∀ i j, o i = o j ↔ p i = p j) (i : J) :
    mass o (o i) = mass p (p i) := by
  simp only [mass_eq,h]

lemma compare [Fintype ι] [Fintype V] (h : ∀ i j, o i = o j ↔ p i = p j) (j : ℕ) :
    rank (mass o) j ≤ rank (mass p) j := by
  refine rank_le ((cell_mass p).sorted.nn _) ?_
  intro b hb S hj hs
  have hx (C : S) : ∃ i, o i = C := mass_pos (hb.trans_le (hs _ C.2))
  choose i hi using hx
  let e : S → V := fun C => p (i C)
  have he : Injective e := by
    intro C D h'
    exact Subtype.ext ((hi C).symm.trans (((h _ _).mpr h').trans (hi D)))
  refine rank_ge (cell_mass p).bound (S:=univ.image e)
    (by rwa [card_image_of_injective _ he,card_univ,Fintype.card_coe]) ?_
  intro C hC
  obtain ⟨D,_,rfl⟩ := mem_image.mp hC
  unfold e
  rw [← mass_same h,hi]
  exact hs D D.2

lemma rename [Fintype ι] [Fintype V] (h : ∀ i j, o i = o j ↔ p i = p j) :
    rank (mass o) = rank (mass p) := by
  funext j
  exact le_antisymm (compare h j) (compare (fun i j => (h i j).symm) j)

def blockOf (R : J → J → Prop) (j : J) := univ.filter (R j)

lemma mem_block {R : J → J → Prop} {i j : J} : i ∈ blockOf R j ↔ R j i := by
  simp [blockOf]

def ranked (π : Perm J) := rank (mass (orbit π))

lemma ranked_relation (π : Perm J) :
    rank (mass (blockOf π.SameCycle)) = ranked π := by
  have he : blockOf π.SameCycle = orbit π := by
    funext i; ext j
    exact mem_block.trans (BoseGas2D.Gas.Tag.mem _ _ _).symm
  rw [he];rfl

lemma ranked_sample [Fintype ι] (π : Perm ι) (s : J → ι) :
    rank (mass (blockOf (fun a b => π.SameCycle (s a) (s b)))) = rank (mass (orbit π ∘ s)) := by
  apply rename
  intro i j
  rw [comp_apply,comp_apply,← Ewens.same]
  constructor
  · intro h
    have h1 : j ∈ blockOf (fun a b => π.SameCycle (s a) (s b)) j := mem_block.mpr .rfl
    rw [← h] at h1
    rw [mem_block] at h1
    exact h1
  intro h
  ext k
  rw [mem_block,mem_block]
  exact ⟨h.symm.trans,h.trans⟩

end Bulk.PD
