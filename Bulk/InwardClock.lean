module

public import Bulk.InwardHeat

/-! # Discrete square-root loss uniformly in the number of subdivisions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Space} {g : Ω' → Space}

def envelope (t : ℝ) := 1 / (√(1+t))^3

def clock (h : ℝ) (i : Fin n) := min (i.val*h) ((n:ℝ)*h-i.val*h)

lemma tick (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 ≤ t) :
    h * root t ≤ 2*(√(t+h)-√t) := by
  have h₀ : 0 < √(1+t) := by positivity
  have h₁ := Real.sqrt_le_sqrt (show t+h ≤ 1+t by linarith)
  have h₂ := Real.sqrt_le_sqrt (show t ≤ 1+t by linarith)
  have h₃ := Real.sqrt_le_sqrt (show t ≤ t+h by linarith)
  rw [root,← mul_div_assoc,mul_one,div_le_iff₀ h₀]
  nlinarith [mul_le_mul_of_nonneg_left (show √(t+h)+√t ≤ 2*√(1+t) by linarith)
    (sub_nonneg.mpr h₃),Real.sq_sqrt ht,Real.sq_sqrt (by positivity : 0 ≤ t+h)]

lemma root_sum (hh : 0 < h) (hh' : h ≤ 1) (n : ℕ) :
    ∑ i : Fin n, h * root (i.val*h) ≤ 2*√(n*h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add_one,add_mul,one_mul]
    linarith [tick hh hh' (by positivity : 0 ≤ n*h)]

lemma sum_min (hh : 0 < h) (p : ℝ → ℝ) (hn : ∀ t, 0 ≤ t → 0 ≤ p t)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → p t ≤ p s) (n : ℕ) :
    ∑ i : Fin n, p (clock h i) ≤ 2 * ∑ i : Fin n, p (i.val*h) := by
  have he := Equiv.sum_comp Fin.revPerm (fun i : Fin n => p (i.val*h))
  rw [two_mul]
  conv_rhs => enter [2];rw [← he]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : (i.rev.val:ℝ)+i.val+1 = n := by
    exact_mod_cast (show i.rev.val+i.val+1 = n by rw [Fin.val_rev];omega)
  have hl : (i.rev.val:ℝ)*h ≤ (n:ℝ)*h-i.val*h := by linarith [congrArg (· * h) hi]
  unfold clock
  rw [_root_.min_def];split
  · exact le_add_of_nonneg_right (hn _ (by positivity))
  exact (ha _ _ (by positivity) hl).trans (le_add_of_nonneg_left (hn _ (by positivity)))

lemma sum_root (hh : 0 < h) (hh' : h ≤ 1) (n : ℕ) :
    ∑ i : Fin n, h * root (clock h i) ≤ 4*√(n*h) := by
  refine (sum_min hh (fun t => h * root t)
    (fun t ht => mul_nonneg hh.le (root_pos ht).le) ?_ n).trans ?_
  · intro s t hs he
    unfold root
    gcongr
  linarith [root_sum hh hh' n]

end Bulk.Inward
