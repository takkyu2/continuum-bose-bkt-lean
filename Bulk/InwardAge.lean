module

public import Bulk.InwardImages

/-! # Distances to the nearer end along a string of periods -/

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

def ago (β u : ℝ) (i : Fin n) := (i.val:ℝ)*β+u

def left (β u : ℝ) (i : Fin n) := (n:ℝ)*β - ago β u i

def age (β u : ℝ) (i : Fin n) := min (ago β u i) (left β u i)

def source (β u : ℝ) (i : Fin n) (x z : Space) :=
  if ago β u i ≤ left β u i then x else z

lemma ago_nn (hb : 0 < β) (hu : 0 ≤ u) (i : Fin n) : 0 ≤ ago β u i := by
  unfold ago;positivity

lemma left_lower (hb : 0 < β) (hu : u ≤ β) (i : Fin n) :
    (i.rev.val:ℝ)*β ≤ left β u i := by
  have he : (i.rev.val:ℝ)+i.val+1 = n := by
    exact_mod_cast (show i.rev.val+i.val+1 = n by rw [Fin.val_rev];omega)
  unfold left ago
  linarith [congrArg (· * β) he]

lemma age_nn (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (i : Fin n) :
    0 ≤ age β u i :=
  le_min (ago_nn hb hu _) ((show 0 ≤ (i.rev.val:ℝ)*β by positivity).trans (left_lower hb hu' _))

lemma age_le (hb : 0 < β) (hu : 0 ≤ u) (i : Fin n) :
    age β u i ≤ (n:ℝ)*β :=
  (min_le_right _ _).trans (sub_le_self _ (ago_nn hb hu _))

lemma distinct (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) {i v : Fin n} (he : i ≠ v) :
    β ≤ age β u i + age β u v := by
  have ht (a z : Fin n) (h : a ≠ z) : β ≤ (a.val:ℝ)*β+z.val*β := by
    have hn : (1:ℝ) ≤ a.val + (z.val:ℝ) := by
      exact_mod_cast (show 1 ≤ a.val + z.val by have : a.val ≠ z.val := fun e => h (Fin.ext e);omega)
    linarith [mul_le_mul_of_nonneg_right hn hb.le]
  have hg (a : Fin n) : (a.val:ℝ)*β ≤ ago β u a := le_add_of_nonneg_right hu
  have hl (a : Fin n) := left_lower hb hu' a
  have hc (a z : Fin n) : β ≤ ago β u a + left β u z := by
    have hz : (z.val:ℝ)+1 ≤ n := by exact_mod_cast z.isLt
    unfold left ago
    linarith [mul_le_mul_of_nonneg_right hz hb.le,show 0 ≤ (a.val:ℝ)*β by positivity]
  unfold age
  rw [_root_.min_def,_root_.min_def]
  split <;> split <;> linarith [ht i v he,ht i.rev v.rev (fun h => he (Fin.rev_injective h)),
    hg i,hg v,hl i,hl v,hc i v,hc v i]

end Bulk.Inward
