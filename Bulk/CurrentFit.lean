module

public import Bulk.CurrentScale

/-! # Volumes and the free returns on the mesoscopic scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

lemma occupation_fit (hd : 0 < d) (hT : 0 < T) (h : critical*(√T)^3 ≤ d)
    (hs : √(1/T) ≤ s) (hr : 16*√(k*(1/T)) ≤ ε*s)
    (he : ε ≤ 1) (hc : 1/critical ≤ c) :
    (k:ℝ) ≤ c*d*s^3 := by
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hh : √(k*(1/T)) ≤ s := by linarith [mul_le_of_le_one_left hs'.le he]
  have h₁ := (Real.sqrt_le_iff.mp hh).2
  have h₂ : critical ≤ d*(1/T)*√(1/T) := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one]
    rw [pow_succ,Real.sq_sqrt hT.le] at h
    have := Real.sqrt_pos.mpr hT
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ critical_pos
  calc
    _ ≤ k*(d*(1/T)*√(1/T)) := by gcongr
    _ = k*(1/T)*d*√(1/T) := by ring
    _ ≤ s^2*d*s := by gcongr
    _ = 1*(d*s^3) := by ring
    _ ≤ (c*critical)*(d*s^3) := by gcongr; exact (div_le_iff₀ critical_pos).mp hc
    _ = _ := by ring

end Bulk.Current
