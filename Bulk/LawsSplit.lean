module

public import Bulk.OrderPhysical

/-! # The tagged cycle length is exactly uniform under a finite uniform permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Half (localSet split_sum joined_sum bias suffix bias_identity)
open Ewens (flat flat_unit)

variable [Fintype ι] [DecidableEq ι]

lemma transpose_sum (i : ι) (g : ℕ → ℝ) :
    (∑ π : Perm ι, ∑ l ∈ Ico 1 (orbit π i).card, g l) =
      ∑ π : Perm ι, ((Fintype.card ι:ℝ) - (orbit π i).card) * g (orbit π i).card := by
  have h1 (π : Perm ι) := split_sum π i univ (mem_univ _) g
  have h2 (π : Perm ι) := joined_sum π i univ (mem_univ _) (g (orbit π i).card)
  simp only [localSet,univ_inter,card_univ] at h1 h2
  simp_rw [← h1,← h2]
  rw [sum_comm,sum_comm (f:=fun π j =>
    if i ≠ j ∧ (π * swap i j).SameCycle i j then g (orbit π i).card else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight (swap i j))
    (fun π => if i ≠ j ∧ π.SameCycle i j then g (orbit (π * swap i j) i).card else 0)]
  simp only [Equiv.coe_mulRight,mul_assoc,swap_mul_self,mul_one]

lemma tag_ratio (i : ι) (f : ℝ → ℝ) :
    avg (flat (Perm ι)) (fun π => f (((orbit π i).card:ℝ)/Fintype.card ι)) =
      suffix f (Fintype.card ι) 1 := by
  let N := Fintype.card ι
  have hp : 0 < (N:ℝ) := by
    haveI : Nonempty ι := ⟨i⟩
    unfold N; positivity
  have h (π : Perm ι) := bias_identity (f:=f)
    (BoseGas2D.Gas.Tag.size π i).1 (BoseGas2D.Gas.Tag.size π i).2
  have he := sum_congr (rfl : (univ : Finset (Perm ι)) = univ) (fun π _ => h π)
  rw [sum_add_distrib,sum_add_distrib,transpose_sum,add_left_inj,← mul_sum,← mul_sum] at he
  have hs := mul_left_cancel₀ hp.ne' he
  unfold avg flat
  rw [← mul_sum,hs,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

lemma tag_law (i : Fin n) (g : ℕ → ℝ) :
    (n:ℝ) * avg (flat (Perm (Fin n))) (fun π => g (n - (orbit π i).card)) =
    ∑ j ∈ range n, g j := by
  have hn : 0 < n := Fin.pos i
  have hp : 0 < (n:ℝ) := by positivity
  let f (x : ℝ) := g (n - ⌊x*n⌋₊)
  have hf (r : ℕ) : f (r/n) = g (n-r) := by
    unfold f; rw [div_mul_cancel₀ _ hp.ne',Nat.floor_natCast]
  have h := tag_ratio i f
  simp only [Fintype.card_fin,Half.suffix,hf,Nat.cast_one,add_sub_cancel_right] at h
  rw [h,mul_div_cancel₀ _ hp.ne']
  refine sum_bij (fun x _ => n-x) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_Ico,mem_range];intros;omega
  · simp only [mem_Ico];intros;omega
  intro y hy
  rw [mem_range] at hy
  exact ⟨n-y,mem_Ico.mpr (by omega),by omega⟩

end Bulk.PD
