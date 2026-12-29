module

public import Bulk.ReefTension
public import Bulk.CovePhysical

/-! # Choosing a fixed number of links before the thermodynamic limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}

lemma budget (hd : 0 < d) (hT : 0 < T) (h : d ≤ T) (hb : 0 < b) :
    ∃ k : ℕ, 1 ≤ k * (d*(1/T)) ∧
      Real.exp (2*(Real.log (1+b/4)/4*d/T)*k) ≤ 1+b/4 := by
  let k := ⌈T/d⌉₊
  have hl : T/d ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 2*(T/d) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ T/d by positivity),
      (one_le_div hd).mpr h]
  refine ⟨k,?_,?_⟩
  · calc
      _ = T/d * (d*(1/T)) := by field_simp
      _ ≤ _ := by gcongr
  have hr : 0 < Real.log (1+b/4) := Real.log_pos (by linarith)
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  refine (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 2*(Real.log (1+b/4)/4*d/T))).trans_eq ?_
  field_simp
  <;> ring

lemma cold_bound (hT : 0 < T) :
    32 ≤ d*(1/T)*√(1/T) ↔ 32*(√T)^3 ≤ d := by
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,pow_succ,Real.sq_sqrt hT.le]
  have hs := Real.sqrt_pos.mpr hT
  field_simp

end Bulk.Reef
