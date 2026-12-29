module

public import Bulk.CutRank

/-! # Convex comparison of the global and local cycle fractions -/

@[expose] public section
noncomputable section

open Equiv Finset
namespace Bulk.Half
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (mem)

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
  (v : ι → V) (A : Finset ι)

def blockOf (i : ι) := univ.filter fun j => v i = v j

omit [DecidableEq ι] in
lemma in_block (i : ι) : i ∈ blockOf v i := mem_filter.mpr ⟨mem_univ _,rfl⟩

omit [DecidableEq ι] in
lemma block_pos (i : ι) : 0 < (blockOf v i).card := card_pos.mpr ⟨i,in_block v i⟩

def localMass (i : ι) := ((blockOf v i ∩ A).card:ℝ) / (blockOf v i).card

lemma localMass_unit (i : ι) : localMass v A i ∈ Set.Icc (0:ℝ) 1 := by
  have hp : (0:ℝ) < (blockOf v i).card := by exact_mod_cast block_pos v i
  exact ⟨by unfold localMass; positivity,(div_le_one hp).mpr
    (Nat.cast_le.mpr (card_le_card inter_subset_left))⟩

lemma localMass_sum (i : ι) : localMass v A i = ∑ j ∈ A, pick v i j := by
  have he : blockOf v i ∩ A = A.filter fun j => v i = v j := by
    ext j
    simp [blockOf,and_comm]
  rw [localMass,he,div_eq_mul_inv]
  simp only [pick,blockOf,← sum_filter,sum_const,nsmul_eq_mul]

lemma localMass_change (f : ℝ → ℝ) :
    ∑ i, localMass v A i * f (localMass v A i) = ∑ j ∈ A, f (localMass v A j) := by
  have he (i : ι) :
      localMass v A i * f (localMass v A i) = ∑ j ∈ A, pick v i j * f (localMass v A j) := by
    rw [localMass_sum v A i,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← localMass_sum]
    by_cases h : v i = v j
    · simp only [localMass,blockOf,h]
    simp [pick,h]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_mul,pick_col,one_mul]

omit [DecidableEq ι] in
lemma flat_jensen [Nonempty ι] {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    (Fintype.card ι:ℝ) * g ((∑ i, x i)/Fintype.card ι) ≤ ∑ i, g (x i) := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have h := hg.map_sum_le (t:=univ) (w:=fun _ : ι => (Fintype.card ι:ℝ)⁻¹)
    (fun i _ => by positivity) (by simp [hn.ne']) (fun i _ => hx i)
  simp only [smul_eq_mul,← div_eq_inv_mul,← sum_div] at h
  rw [mul_comm]
  exact (le_div_iff₀ hn).mp h

lemma localMass_jensen [Nonempty ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    ∑ _ ∈ A, f ((A.card:ℝ)/Fintype.card ι) ≤ ∑ i ∈ A, f (localMass v A i) := by
  have h := flat_jensen hf (localMass v A) (localMass_unit v A)
  have he := localMass_change v A (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at he
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  rw [he,localMass_change v A f,← mul_assoc,mul_div_cancel₀ _ hn.ne'] at h
  rwa [sum_const,nsmul_eq_mul]

def localRatio (π : Perm ι) (i : ι) := localMass v (orbit π i) i

lemma orbit_split (π : Perm ι) (f : Finset ι → ι → ℝ) :
    ∑ i, f (orbit π i) i = ∑ a : Finset ι, ∑ i ∈ univ.filter (fun i => orbit π i = a), f a i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

lemma orbit_fiber (π : Perm ι) (a : Finset ι) (i : ι) (hi : orbit π i = a) :
    univ.filter (fun j => orbit π j = a) = a := by
  subst a
  ext j
  simp only [mem_filter,mem_univ,true_and,mem]
  constructor
  · intro he
    rw [← mem,← he,mem]
  intro h
  ext x
  rw [mem,mem]
  exact ⟨h.trans,h.symm.trans⟩

lemma local_jensen [Nonempty ι] (π : Perm ι) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t)) :
    ∑ i, f (((orbit π i).card:ℝ)/Fintype.card ι) ≤ ∑ i, f (localRatio v π i) := by
  rw [orbit_split π (fun a _ => f (a.card/Fintype.card ι)),
    show (∑ i, f (localRatio v π i)) = _ from orbit_split π (fun a i => f (localMass v a i))]
  refine sum_le_sum fun a _ => ?_
  by_cases h : ∃ i, orbit π i = a
  · obtain ⟨i,hi⟩ := h
    rw [orbit_fiber π a i hi]
    exact localMass_jensen v a hf
  have he : univ.filter (fun i => orbit π i = a) = ∅ := by
    ext i
    simp [show orbit π i ≠ a from fun h' => h ⟨i,h'⟩]
  rw [he,sum_empty,sum_empty]

end Bulk.Half
