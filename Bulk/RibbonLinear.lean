module

public import Bulk.RibbonSector

/-! # Linearity on bounded tests in a fixed sector -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)

  [Fintype ι] (P : Finset ι) (k : ℕ) (A : Finset ι) (W : Set (ι → S))
  {F H : Perm ι → (ι → S) → ℝ}

lemma total_const (b : ℝ) (F : Perm ι → (ι → S) → ℝ) :
    total G P k A W (fun π X => b * F π X) = b * total G P k A W F := by
  simp [total,integral_const_mul,mul_sum]

lemma total_add (hf : ∀ π, Nice (F π)) (hh : ∀ π, Nice (H π)) :
    total G P k A W (fun π X => F π X + H π X) = total G P k A W F + total G P k A W H := by
  simp only [total,integral_add ((hf _).int _) ((hh _).int _), sum_add_distrib]

lemma total_nn (hf : ∀ π X, 0 ≤ F π X) : 0 ≤ total G P k A W F :=
  sum_nonneg fun _ _ => integral_nonneg (hf _)

lemma total_finite {α : Type} (s : Finset α) {f : α → Perm ι → (ι → S) → ℝ}
    (h : ∀ a π, Nice (f a π)) :
    total G P k A W (fun π X => ∑ a ∈ s, f a π X) = ∑ a ∈ s, total G P k A W (f a) := by
  unfold total
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun π _ => integral_finsetSum s fun a _ => (h a π).int _

lemma total_list {α : Type} (M : List α) {f : α → Perm ι → (ι → S) → ℝ}
    (h : ∀ a π, Nice (f a π)) (hf : ∀ π, Nice (F π)) :
    (M.map fun a => total G P k A W (fun π X => f a π X * F π X)).sum =
      total G P k A W (fun π X => (M.map fun a => f a π X).sum * F π X) := by
  have hn (π : Perm ι) (N : List α) :
      Nice (fun X => (N.map fun a => f a π X).sum) := by
    induction N with
    | nil => exact Nice.const 0
    | cons a N ih => exact (h a π).add ih
  induction M with
  | nil => simp [total]
  | cons a M ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    rw [ih,total_add G P k A W (F:=fun π X => f a π X * F π X) (fun π => (h a π).mul (hf π))
      (H:=fun π X => (M.map fun a => f a π X).sum * F π X) (fun π => (hn π M).mul (hf π))]

omit [Fintype ι] [DecidableEq ι] in
lemma list_nice {α : Type} (M : List α) {f : α → (ι → S) → ℝ}
    (h : ∀ a, Nice (f a)) :
    Nice (fun X => (M.map fun a => f a X).sum) := by
  induction M with
  | nil => exact Nice.const 0
  | cons a M ih => exact (h a).add ih

lemma list_mono {α : Type} (M : List α) {f g : α → ℝ} (h : ∀ a ∈ M, f a ≤ g a) :
    (M.map f).sum ≤ (M.map g).sum := by
  induction M with
  | nil => simp
  | cons a M ih =>
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma list_factor {α : Type} (M : List α) (b : ℝ) (f : α → ℝ) :
    (M.map (fun a => b * f a)).sum = b * (M.map f).sum := by
  induction M with
  | nil => simp
  | cons a M ih => simp [ih,mul_add]

end Bulk.Ribbon
