module

public import Bulk.MosaicPrior

/-! # Same-cycle lower bound with a local weight on the incoming transition -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net
open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k K l J d : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

namespace Mosaic

variable {v : ι → V} {w : Perm ι → ℝ} {i r t : ι} {π : Perm ι}

structure Local (P : Finset ι) (i : ι) (f : Perm ι → ℝ) : Prop where
  nn : ∀ π, 0 ≤ f π
  le : ∀ π, f π ≤ 1
  fixed : ∀ r ∈ P, ∀ t ∈ P, i ≠ r → i ≠ t → ∀ π, f (swap r t * π) = f π

variable {f : Perm ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma link_hit (h : Red π P {r} i) (t : ι) : hit π i t = hit π r t := by
  have he := Flock.red_link h
  exact congrArg mark (propext ⟨he.trans,he.symm.trans⟩)

lemma slice_join (hw : UnitLaw w) (hu : UniformAt v w) (h : Level v P)
    (hr : r ∈ P) (ht : t ∈ P) (hir : i ≠ r) (hit' : i ≠ t) (hf : Local P i f) :
    avg w (fun π => ink π P {r} i * (f π - 2 * (f π * hit π i t))) ≤ 0 := by
  let F := fun π => ink π P {r} i * (f π - 2 * (f π * hit π i t))
  have hh (π) : F π + F (swap r t * π) ≤ 0 := by
    have he : ink (swap r t * π) P {r} i = ink π P {r} i := by
      simpa only [swap_apply_of_ne_of_ne hir hit'] using ink_swap hr ht {r} π i
    unfold F
    rw [he,hf.fixed r hr t ht hir hit']
    by_cases hj : Red π P {r} i
    · have hj' := red_swap hr ht hj
      rw [swap_apply_of_ne_of_ne hir hit'] at hj'
      rw [link_hit hj,link_hit hj',show ink π P {r} i = 1 from ite_eq_left hj]
      linarith only [mul_le_mul_of_nonneg_left (join_or π r t) (hf.nn π)]
    rw [show ink π P {r} i = 0 from ite_eq_right hj]
    simp
  have he := hw.bound hh
  rw [avg_add,← swap_avg hu h hr ht F] at he
  change avg w F ≤ _
  linarith

lemma paid_join (hw : UnitLaw w) (hu : UniformAt v w) (h : Level v P) (hi : i ∈ P)
    (ht : t ∈ P) (hf : Local P i f) :
    avg w f - 2 * avg w (fun π => f π * hit π i t) ≤ avg w (fun π => ink π P {i} i) := by
  by_cases hit' : i = t
  · subst t
    simp only [hit_self,mul_one]
    linarith [hw.nonneg hf.nn,hw.nonneg (fun π => (ink_mem π P {i} i).1)]
  let H := fun r π => ink π P {r} i * (f π - 2 * (f π * hit π i t))
  have he (r) (hr : r ∈ P) : avg w (H r) ≤ if r = i then avg w (fun π => ink π P {i} i) else 0 := by
    split
    next he =>
      subst r
      refine hw.mono fun π => mul_le_of_le_one_right (ink_mem π P {i} i).1 ?_
      linarith [hf.le π,mul_nonneg (hf.nn π) (hit_mem π i t).1]
    next he => exact slice_join hw hu h hr ht (Ne.symm he) hit' hf
  have hg := Finset.sum_le_sum he
  rw [← avg_sum w P H,Finset.sum_ite_eq' _ i,ite_eq_left hi] at hg
  simp only [H,← Finset.sum_mul,prior_sum _ hi,one_mul,avg_sub,avg_left] at hg
  exact hg

theorem local_half (hw : UnitLaw w) (hu : UniformAt v w) (h : Level v P) (hi : i ∈ P)
    (ht : t ∈ P) (hf : Local P i f) :
    avg w f / 2 - 1 / (2 * (P.card:ℝ)) ≤ avg w (fun π => f π * hit π i t) := by
  have hn : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,hi⟩)
  have he : avg w (fun π => ink π P {i} i) = 1 / (P.card:ℝ) := by
    rw [eq_div_iff hn.ne',mul_comm]
    exact loopback hw hu h hi
  have hb := paid_join hw hu h hi ht hf
  rw [he] at hb
  rw [show 1 / (2 * (P.card:ℝ)) = 1 / (P.card:ℝ) / 2 by ring]
  linarith only [hb]

end Mosaic
end Bulk.Net
