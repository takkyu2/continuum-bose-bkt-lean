module

public import Bulk.MosaicPaid
public import Bulk.MosaicDeficit

/-! # The same-cycle kernel as a sum of squares, and a test at a single site -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net.Mosaic
open Bulk.Block Bulk.Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

def gram (π : Perm ι) (u v : ι → ℝ) :=
  ∑ i, u i * (∑ t, v t * hit π i t)

omit [Fintype ι] [DecidableEq ι] in
lemma reciprocal (π : Perm ι) (i t : ι) : hit π i t = hit π t i :=
  congrArg mark (propext ⟨fun h => h.symm,fun h => h.symm⟩)

omit [DecidableEq ι] in
lemma gram_comm (π : Perm ι) (u v : ι → ℝ) : gram π u v = gram π v u := by
  simp only [gram,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by
    rw [reciprocal,mul_left_comm]

omit [DecidableEq ι] in
lemma square (π : Perm ι) (u : ι → ℝ) : 0 ≤ gram π u u := by
  let F := π.SameCycle
  have he (i t : ι) : hit π i t = if F t = F i then 1 else 0 := by
    have h : π.SameCycle i t ↔ F t = F i := by
      refine ⟨fun h => funext fun k => propext ⟨h.trans,h.symm.trans⟩,fun e => ?_⟩
      change F i t
      rw [← e]
    simp only [hit,mark,h]
  rw [gram,← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image F) (g := F)
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  refine Finset.sum_nonneg fun s _ => ?_
  let D := Finset.univ.filter fun i => F i = s
  have hs (i) (hi : i ∈ D) : (∑ t, u t * hit π i t) = ∑ t ∈ D, u t := by
    simp only [he,(Finset.mem_filter.mp hi).2,mul_ite,mul_zero,mul_one,D,Finset.sum_filter]
  rw [Finset.sum_congr (s₁ := D) rfl (fun i hi => congrArg (u i * ·) (hs i hi)),
    ← Finset.sum_mul]
  exact mul_self_nonneg _

omit [DecidableEq ι] in
lemma tangent (π : Perm ι) (u v : ι → ℝ) (a : ℝ) :
    2*a*gram π u v ≤ gram π u u + a^2 * gram π v v := by
  have h := square π (fun i => u i - a*v i)
  have hl (w : ι → ℝ) : gram π (fun i => u i - a*v i) w = gram π u w - a * gram π v w := by
    simp only [gram,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hl,gram_comm π u,hl,gram_comm π v (fun i => u i - a*v i),hl,gram_comm π v u] at h
  linarith only [h]

def row (G : Network ι V b m) (z : Point) (i : ι) : ℝ := if i ∈ labels G {z} then 1 else 0

lemma row_sum (hz : G.primary 0 z) (u : ι → ℝ) :
    (∑ i, row G z i * u i) = ∑ l, u (G.label z l) := by
  have he : labels G {z} = Finset.univ.image (G.label z) := by ext; simp [labels_mem]
  have hi : Function.Injective (G.label z) := fun _ _ h => (G.inj z hz z hz _ _ h).2
  simp only [row,ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,he,Finset.sum_image hi.injOn]

lemma cross (hz : G.primary 0 z) (π : Perm ι) (u : ι → ℝ) :
    gram π u (row G z) = ∑ i, u i * ∑ l, hit π i (G.label z l) := by
  simp only [gram,row_sum hz]

end Bulk.Net.Mosaic
