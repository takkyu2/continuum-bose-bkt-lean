module

public import Bulk.MosaicGram

/-! # Exact diagonal correction for a uniformly wired bundle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net.Mosaic
open Bulk.Block Bulk.Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

variable {i t : ι} {w : Perm ι → ℝ} {v : ι → V}

lemma exact_half (hw : UnitLaw w) (hu : UniformAt v w) (hv : v i = v t) (hne : i ≠ t) :
    avg w (fun π => hit π i t) = 1/2 := by
  have he : frame w (swap i t) = w := funext (hu _ _ hv)
  have hh := avg_frame w i t (fun π => hit π i t)
  rw [he] at hh
  simp only [hit,Half.toggle_left _ hne,mark_not,avg_sub,hw.const] at hh
  unfold hit
  linarith only [hh]

lemma bundle_half (hz : G.primary 0 z) (l : Slot m) :
    avg G.weight (fun π => ∑ r, hit π (G.label z l) (G.label z r)) =
      (32*(m:ℝ)+1)/2 := by
  have he (r : Slot m) :
      avg G.weight (fun π => hit π (G.label z l) (G.label z r)) =
        1/2 + if r = l then 1/2 else 0 := by
    by_cases h : r = l
    · subst r
      simp [G.unit.const]
      norm_num
    rw [ite_eq_right h,add_zero]
    exact exact_half G.unit G.uniform ((G.source z hz l).trans (G.source z hz r).symm)
      (fun e => h (G.inj z hz z hz l r e).2.symm)
  rw [avg_sum _ _ (fun r π => hit π (G.label z l) (G.label z r))]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    slot_card,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  push_cast
  ring

lemma row_half (hz : G.primary 0 z) :
    avg G.weight (fun π => gram π (row G z) (row G z)) =
      (32*(m:ℝ)) * ((32*m+1)/2) := by
  simp only [cross hz,row_sum hz]
  rw [avg_sum _ _ (fun l π => ∑ r, hit π (G.label z l) (G.label z r))]
  simp only [bundle_half hz,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,slot_card]
  push_cast
  rfl

lemma cross_sum (hb : 0 < b) (G : Network ι V b m) (j : ℕ) (x : Point) (π : Perm ι) (u : ι → ℝ) :
    (∑ z ∈ sites G j x, gram π u (row G z)) =
      cap b m j * ∑ i, u i * shareOf (mass G j x) (cap b m j) π i := by
  have hp (z) (hz : z ∈ sites G j x) := site_primary hz
  rw [Finset.sum_congr rfl (fun _ hz => cross (hp _ hz) π u),Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,mul_left_comm,shareOf,mul_div_cancel₀ _ (G.cap hb j).ne']
  rw [mass,labels,Finset.sum_image (label_inj hp).injOn,Fintype.sum_prod_type,
    ← Finset.sum_coe_sort (sites G j x) (fun z => ∑ l, hit π i (G.label z l))]

end Bulk.Net.Mosaic
