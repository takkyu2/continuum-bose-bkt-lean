module

public import Bulk.HalfToggle
public import Gas.Marker

/-! # Comparing global and local sampling of the actual particle labels -/

@[expose] public section
noncomputable section

open Equiv Finset
namespace Bulk.Half

open Classical Wire
open BoseGas2D.Gas (orbit)

variable {ι V : Type} [Fintype ι] [DecidableEq V] (v : ι → V)

/-- Choose a second label uniformly from the colour class, with replacement. -/
def pick (i j : ι) : ℝ :=
  if v i = v j then ((univ.filter fun k => v i = v k).card : ℝ)⁻¹ else 0

lemma pick_nn (i j : ι) : 0 ≤ pick v i j := by unfold pick; split <;> positivity

lemma pick_symm (i j : ι) : pick v i j = pick v j i := by
  by_cases h : v i = v j
  · simp only [pick,h]
  simp [pick,h,Ne.symm h]

lemma pick_sum (i : ι) : ∑ j, pick v i j = 1 := by
  let S := univ.filter fun k => v i = v k
  have hS : 0 < S.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  simp only [pick,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hS.ne')

lemma pick_col (j : ι) : ∑ i, pick v i j = 1 := by
  simp_rw [fun i => pick_symm v i j]
  exact pick_sum v j

lemma diag [Fintype V] : ∑ i, pick v i i ≤ (Fintype.card V:ℝ) := by
  let f (a : V) (i : ι) : ℝ :=
    if v i = a then ((univ.filter fun k => a = v k).card:ℝ)⁻¹ else 0
  have he (i : ι) : ∑ a, f a i = pick v i i := by simp [f,pick]
  rw [sum_congr rfl (fun i _ => (he i).symm),sum_comm]
  refine le_trans (sum_le_sum (g:= fun _ => (1:ℝ)) fun a _ => ?_) (by simp)
  simp only [f,← sum_filter,sum_const,nsmul_eq_mul]
  have hh : (univ.filter fun i => v i = a) = (univ.filter fun i => a = v i) :=
    filter_congr fun i _ => eq_comm
  rw [hh]
  generalize ((univ.filter fun i => a = v i).card : ℝ) = r
  by_cases hr : r = 0
  · simp [hr]
  rw [mul_inv_cancel₀ hr]

lemma average_sq (f : ι → ℝ) :
    (∑ i, f i)^2 ≤ Fintype.card ι * ∑ i, ∑ j, pick v i j * (f i * f j) := by
  let g (i : ι) := ∑ j, pick v i j * f j
  have hg : ∑ i, g i = ∑ i, f i := by
    unfold g
    rw [sum_comm]
    simp_rw [← sum_mul,pick_col,one_mul]
  have hgg (i j : ι) : pick v i j * (g i * f j) = pick v i j * (g j * f j) := by
    by_cases h : v i = v j
    · simp only [g,pick,h]
    simp [pick,h]
  have hq : ∑ i, g i ^ 2 = ∑ i, ∑ j, pick v i j * (f i * f j) := by
    calc
      _ = ∑ i, ∑ j, pick v i j * (g j * f j) := by
        refine sum_congr rfl fun i _ => ?_
        simp_rw [← hgg i, mul_left_comm _ (g i), ← mul_sum]
        rw [sq]
      _ = ∑ j, g j * f j := by rw [sum_comm]; simp_rw [← sum_mul,pick_col,one_mul]
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        unfold g
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=g)
  rwa [card_univ,hg,hq] at h

lemma hit_eq (π : Perm ι) (i j : ι) :
    hit π i j = ∑ a : Finset ι, mark (orbit π i = a) * mark (orbit π j = a) := by
  have he : π.SameCycle i j ↔ orbit π i = orbit π j := by
    constructor
    · intro h
      ext k
      simp only [BoseGas2D.Gas.Tag.mem]
      exact ⟨h.symm.trans,h.trans⟩
    · intro h
      rw [← BoseGas2D.Gas.Tag.mem,h,BoseGas2D.Gas.Tag.mem]
  rw [sum_eq_single_of_mem (orbit π j) (mem_univ _) (fun a _ ha => by
    rw [mark_false (Ne.symm ha),mul_zero]),mark_true rfl,mul_one,hit,he]

lemma global_le (π : Perm ι) :
    ∑ i, ∑ j, hit π i j ≤ Fintype.card ι * ∑ i, ∑ j, pick v i j * hit π i j := by
  let f (a : Finset ι) (i : ι) := mark (orbit π i = a)
  have h (w : ι → ι → ℝ) :
      ∑ i, ∑ j, w i j * hit π i j =
      ∑ a : Finset ι, ∑ i, ∑ j, w i j * (f a i * f a j) := by
    simp_rw [hit_eq,mul_sum]
    rw [sum_comm (s:=univ) (t:=(univ : Finset ι)) (f:=fun (a : Finset ι) i => ∑ j, w i j * (f a i * f a j))]
    exact sum_congr rfl fun i _ => sum_comm
  have hone := h (fun _ _ => 1)
  simp only [one_mul,← mul_sum,← sum_mul,← sq] at hone
  rw [hone,h (pick v),mul_sum]
  exact sum_le_sum fun a _ => average_sq v (f a)

variable {n : ℕ}

def fraction (π : Perm (Fin (n+1))) : ℝ :=
  (∑ i, (((orbit π i).card - 1 : ℕ) : ℝ)) / (((n+1:ℕ):ℝ) * n)

lemma fraction_nn (π : Perm (Fin (n+1))) : 0 ≤ fraction π := by unfold fraction; positivity

lemma sample_le (v : Fin (n+1) → V) (π : Perm (Fin (n+1))) :
    (n:ℝ)*fraction π ≤ ∑ i, ∑ j, pick v i j * hit π i j := by
  have hh : ∑ i, (((orbit π i).card-1:ℕ):ℝ) ≤ ∑ i, ∑ j, hit π i j := by
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit π i))
      fun j _ _ => (hit_mem π i j).1)
    unfold hit
    rw [sum_congr rfl (f:=fun j => mark (π.SameCycle i j)) (g:= fun _ => (1:ℝ)) (fun j hj =>
      mark_true ((BoseGas2D.Gas.Tag.mem π i j).mp hj)),sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have h := hh.trans (global_le v π)
  rw [Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [show (n:ℝ)=0 by simp [hn],zero_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (pick_nn _ _ _) (hit_mem _ _ _).1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [fraction,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h hn'.le) (le_of_eq ?_)
  ring

end Bulk.Half
