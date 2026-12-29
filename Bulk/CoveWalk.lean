module

public import Bulk.CoveHead
public import Bulk.FreePathsWalk
public import Bulk.Pair

/-! # Free heat and the bound for repeated exposure to a local potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

def walk (s : ℝ) (p q : Space) := ENNReal.ofReal (Bulk.heat s (q-p))

@[fun_prop] lemma walk_meas {Ω : Type} [MeasurableSpace Ω] {f g : Ω → Space}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun w => walk s (f w) (g w) := by
  unfold walk; fun_prop

lemma walk_int (hs : 0 < s) (X : Space) : (∫⁻ y, walk s X y) = 1 := by
  unfold walk
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (Bulk.heat s z)),lintegral_heat hs]

lemma walk_join (hs : 0 < s) (ht : 0 < t) (X Y : Space) :
    (∫⁻ y, walk s X y * walk t y Y) = walk (s+t) X Y := lintegral_heat_mul_heat hs ht X Y

def profile (t : ℝ) := (1+t) * √(1+t)

lemma profile_pos (ht : 0 ≤ t) : 0 < profile t := by unfold profile; positivity

lemma falling (hs : 0 < s) (ht : 0 ≤ t) :
    s / profile (t+s) ≤ 2 / √(1+t) - 2 / √(1+(t+s)) := by
  have ha := Real.sqrt_pos.mpr (show 0 < 1+t by positivity)
  have hb := Real.sqrt_pos.mpr (show 0 < 1+(t+s) by positivity)
  have h₀ := Real.sq_sqrt (show 0 ≤ 1+t by positivity)
  have h₁ := Real.sq_sqrt (show 0 ≤ 1+(t+s) by positivity)
  let p := √(1+t)
  let q := √(1+(t+s))
  have hq : p ≤ q := Real.sqrt_le_sqrt (by linarith)
  have he : s = (q-p)*(q+p) := by unfold p q; nlinarith
  rw [profile,← h₁,Real.sqrt_sq hb.le]
  change s / (q^2*q) ≤ 2/p - 2/q
  have hp : 0 < p := ha
  have hq' : 0 < q := hb
  field_simp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left
    (show (q+p)*p ≤ 2*q^2 by nlinarith) (sub_nonneg.mpr hq)]

lemma total_cost (hs : 0 < s) (j : ℕ) :
    ∑ i ∈ range j, s / profile (((i+1:ℕ):ℝ)*s) ≤ 2 - 2/√(1+(j:ℝ)*s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    linarith [falling hs (show 0 ≤ (j:ℝ)*s by positivity)]

end Bulk.Cove
