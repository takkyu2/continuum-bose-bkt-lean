module

public import Bulk.WireEvent

/-! # Sampling a fixed number of labels without replacement -/

@[expose] public section
noncomputable section
open Equiv Finset
namespace Bulk.Ribbon
open Wire

variable {ι : Type} (P : Finset ι) (σ : Perm ι) {i j : ι}

def draw (P : Finset ι) (σ : Perm ι) := P.map σ.symm.toEmbedding

@[simp] lemma draw_mem : i ∈ draw P σ ↔ σ i ∈ P := by
  simp [draw]

@[simp] lemma draw_card : (draw P σ).card = P.card := card_map _

variable [Fintype ι] [DecidableEq ι]

def law (_ : Perm ι) : ℝ := (Fintype.card (Perm ι):ℝ)⁻¹

lemma unit : UnitLaw (law (ι:=ι)) := by
  refine ⟨fun σ => by unfold law; positivity,?_⟩
  simp [law]

def inside (P : Finset ι) (i : ι) (σ : Perm ι) := mark (i ∈ draw P σ)

def rate (P : Finset ι) : ℝ := (P.card:ℝ)/Fintype.card ι

omit [DecidableEq ι] in
lemma rate_nn : 0 ≤ rate P := by unfold rate; positivity

omit [DecidableEq ι] in
lemma rate_le : rate P ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [rate]
  | inr h => exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (card_le_univ _))

omit [Fintype ι] in
lemma inside_sum (C : Finset ι) :
    ∑ i ∈ C, inside P i σ = ((C ∩ draw P σ).card:ℝ) := by
  have h (i : ι) : inside P i σ = if i ∈ draw P σ then 1 else 0 := by
    by_cases hi : i ∈ draw P σ
    · rw [inside,mark_true hi,ite_eq_left hi]
    rw [inside,mark_false hi,ite_eq_right hi]
  simp_rw [h,← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]

lemma inside_avg (i : ι) : avg law (inside P i) = rate P := by
  have h (j : ι) : avg law (inside P j) = avg law (inside P i) := by
    unfold avg law
    rw [← Equiv.sum_comp (Equiv.mulRight (swap i j))
      (fun σ : Perm ι => (Fintype.card (Perm ι):ℝ)⁻¹ * inside P i σ)]
    simp [inside]
  have h₁ := avg_sum law univ (inside P)
  simp only [inside_sum,univ_inter,draw_card,h,unit.const,sum_const,card_univ,nsmul_eq_mul] at h₁
  have : Nonempty ι := ⟨i⟩
  rw [rate,eq_div_iff (by positivity),mul_comm]
  exact h₁.symm

lemma pair_same (i : ι) (hj : j ≠ i) {l : ι} (hl : l ≠ i) :
    avg law (fun σ => inside P i σ * inside P j σ) =
      avg law (fun σ => inside P i σ * inside P l σ) := by
  unfold avg law
  rw [← Equiv.sum_comp (Equiv.mulRight (swap l j)) (fun σ : Perm ι =>
    (Fintype.card (Perm ι):ℝ)⁻¹ * (inside P i σ * inside P l σ))]
  simp [inside,swap_apply_of_ne_of_ne hl.symm hj.symm]

lemma pair_avg (hne : j ≠ i) :
    avg law (fun σ => inside P i σ * inside P j σ) ≤ rate P ^ 2 := by
  have : Nonempty ι := ⟨i⟩
  let b := avg law (fun σ => inside P i σ * inside P j σ)
  have h₁ : (Fintype.card ι:ℝ) * rate P = P.card := mul_div_cancel₀ _ (by positivity)
  have hh : (Fintype.card ι:ℝ) > 1 := by
    exact_mod_cast (Fintype.one_lt_card_iff.mpr ⟨j,i,hne⟩)
  have he : avg law (fun σ => inside P i σ * ∑ l, inside P l σ) =
      (rate P) + ((Fintype.card ι:ℝ) - 1) * b := by
    simp only [mul_sum]
    rw [avg_sum law univ (fun l σ => inside P i σ * inside P l σ),
      ← add_sum_erase _ _ (mem_univ i)]
    have ho (σ : Perm ι) : inside P i σ * inside P i σ = inside P i σ := by
      by_cases h : i ∈ draw P σ <;> unfold inside <;> simp only [mark,h,ite_true,ite_false,mul_one,mul_zero]
    simp_rw [ho,inside_avg]
    congr 1
    rw [sum_congr rfl (g:=fun _ => b) (fun l hl => pair_same P i (mem_erase.mp hl).1 hne),
      sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos),Nat.cast_one]
  simp only [inside_sum,univ_inter,draw_card,avg_right,inside_avg] at he
  change b ≤ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
  nlinarith [congrArg (fun t => t * rate P) h₁,rate_nn P,rate_le P]

end Bulk.Ribbon
