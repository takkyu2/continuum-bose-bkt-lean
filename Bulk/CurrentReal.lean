module

public import Bulk.CurrentPlan

/-! # Real sufficient conditions for the induction on particle number -/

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

lemma plan_real {x y r z b : ℝ} (hr : Rule hv hL ht s (ENNReal.ofReal x) (ENNReal.ofReal y))
    (hs : 0 < s) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hz : 1 ≤ z)
    (h₁ : k*x ≤ 2*b) (h₂ : (k:ℝ) ≤ r) (h₃ : 4*y ≤ r)
    (h₄ : ENNReal.ofReal (64*s^3)*((ENNReal.ofReal b+1)*turns L t k 0 0) ≤ ENNReal.ofReal r)
    (h₅ : 16*z^(k+1) ≤ k*x) (hw : 16*√(k*t) ≤ ε*s) (h₆ : 16*(z^(k+1)*ε) ≤ 1) :
    Plan hv hL ht s ε k (ENNReal.ofReal x) (ENNReal.ofReal y) (ENNReal.ofReal z)
      (ENNReal.ofReal b) (ENNReal.ofReal r) := by
  have h0 := zero_lt_one.trans_le hz
  have hb₁ := ENNReal.ofReal_le_ofReal h₁
  have hb₂ := ENNReal.ofReal_le_ofReal h₂
  have hb₃ := ENNReal.ofReal_le_ofReal h₃
  have hb₅ := ENNReal.ofReal_le_ofReal h₅
  have hb₆ := ENNReal.ofReal_le_ofReal h₆
  have hz' := ENNReal.ofReal_le_ofReal hz
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_pow,ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one] at hb₁ hb₂ hb₃ hb₅ hb₆ hz'
  exact ⟨hr,hs,hk,by positivity,hb₁,hz',ENNReal.ofReal_ne_top,by positivity,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
    hb₂,hb₃,h₄,hb₅,hw,hb₆⟩

end Bulk.Current
