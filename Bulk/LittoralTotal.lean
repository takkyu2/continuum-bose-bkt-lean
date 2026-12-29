module

public import Bulk.LittoralSort

/-! # All particle numbers up to a finite cutoff -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Littoral
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open BoseGas2D.Gas (orbit links pairSum)
open Shore (dens dens_meas)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q k n m i j r l N : ℕ} {S : Type} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {g : S → ℝ} {a b x y C : ℝ}
    {π : Perm ι} {σ : Perm κ} {X : ι → S} {Y : κ → S}

open Basin
open BoseGas2D.Gas (links_permCongr pairSum_comp lintegral_comp_relabel lintegral_sum_type)
variable {G : Model S} {F U : Obs S} {w f : S → ℝ}


lemma triangle (A : ℕ → ℕ → ℝ≥0∞) (h : ∀ n i, q ≤ i → A n i = 0) (N : ℕ) :
    (∑ n ∈ range N, ∑ i ∈ range (n+1), A (n-i) i) =
      ∑ n ∈ range (N+1), ∑ i ∈ range q, if n+i < N then A n i else 0 := by
  have he (n : ℕ) : ∑ i ∈ range (n+1), A (n-i) i =
      ∑ i ∈ range q, if i ≤ n then A (n-i) i else 0 := by
    rw [← sum_filter]
    refine (sum_subset (s₁:=(range q).filter (· ≤ n)) (s₂:=range (n+1))
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) ?_).symm
    intro i hi hn
    exact h _ i (le_of_not_gt (fun hl => hn (mem_filter.mpr ⟨mem_range.mpr hl,
      Nat.le_of_lt_succ (mem_range.mp hi)⟩)))
  simp_rw [he]
  rw [sum_comm,sum_comm (s:=range (N+1))]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun n _ => n-i) (fun n _ => n+i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn;simp only [mem_filter,mem_range] at *;omega
  · intro n hn;simp only [mem_filter,mem_range] at *;omega
  · intro n hn;exact Nat.sub_add_cancel (mem_filter.mp hn).2
  · intro n _;omega

lemma sorted (hg : Measurable g) (hF : Legal F) (G : Model S) (q r N : ℕ) :
    ((r+1:ℕ):ℝ≥0∞) * total G N (tier q g (r+1) F) =
      ∑ n ∈ range (N+1), ∑ i ∈ range q, if n+i < N then cellMass G q g r F n i else 0 := by
  rw [total,sum_range_succ',zero_entry,add_zero,mul_sum]
  simp_rw [sort_entry hg hF]
  exact triangle _ (fun n _ hi => past G g F r n hi) N

lemma part_mono (G : Model S)
    {P Q : Perm (Fin n) → (Fin n → S) → ℝ≥0∞}
    (h : ∀ π X, P π X ≤ Q π X) : part G n P ≤ part G n Q :=
  mul_le_mul_right (sum_le_sum fun π _ =>
    lintegral_mono fun X => mul_le_mul_right (h π X) _) _

lemma total_mono (h : ∀ n ≤ N, ∀ (π : Perm (Fin n)) X, F _ π X ≤ U _ π X) :
    total G N F ≤ total G N U :=
  sum_le_sum fun n hn => part_mono G (h n (Nat.le_of_lt_succ (mem_range.mp hn)))

lemma part_mul (G : Model S) (n : ℕ) (P : Perm (Fin n) → (Fin n → S) → ℝ≥0∞)
    {u : ℝ≥0∞} (hu : u ≠ ∞) :
    u * part G n P = part G n (fun π X => u * P π X) := by
  rw [part,part,mul_left_comm,mul_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  rw [← lintegral_const_mul' _ _ hu]
  exact lintegral_congr fun _ => mul_left_comm ..

lemma total_mul (G : Model S) (N : ℕ) (F : Obs S) {u : ℝ≥0∞} (hu : u ≠ ∞) :
    u * total G N F = total G N (fun ι _ _ π X => u * F ι π X) := by
  rw [total,total,mul_sum]
  exact sum_congr rfl fun _ _ => part_mul _ _ _ hu

lemma part_sum {α : Type} (G : Model S) (n : ℕ) (P : α → Perm (Fin n) → (Fin n → S) → ℝ≥0∞)
    (A : Finset α) (hP : ∀ i ∈ A, ∀ π, Measurable (P i π)) :
    ∑ i ∈ A, part G n (P i) = part G n (fun π X => ∑ i ∈ A, P i π X) := by
  simp only [part,← mul_sum]
  rw [sum_comm]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  erw [← lintegral_finsetSum _ fun i hi => (dens_meas G.links G.pair π).mul (hP i hi π)]
  exact lintegral_congr fun _ => (mul_sum ..).symm

lemma total_sum {α : Type} (G : Model S) (N : ℕ) (P : α → Obs S)
    (A : Finset α) (hP : ∀ i ∈ A, Legal (P i)) :
    ∑ i ∈ A, total G N (P i) = total G N (fun ι _ _ π X => ∑ i ∈ A, P i ι π X) := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun n _ => part_sum G n (fun i => P i _) A
    (fun i hi π => (hP i hi).meas π)

end Bulk.Littoral
