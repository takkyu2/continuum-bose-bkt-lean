module

public import Bulk.MarshOuter
public import Bulk.RushFits

/-! # Dimensionless costs of the closed, open and surviving terms -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marsh
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

def rate (I C F η : ℝ) :=
  Real.exp (12*I) * ((1024*η^2 + 8*C*η^4) + (F*η+η)*(2*C))

lemma choose (I C F : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ rate I C F η ≤ ε := by
  have hh : Tendsto (rate I C F) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (rate I C F) := by unfold rate;fun_prop
    simpa [ContinuousWithinAt,rate] using hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
  exact (eventually_mem_nhdsWithin.and
    ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
      (hh.eventually (ge_mem_nhds he)))).exists

lemma cubed (hd : 0 < d) (A : ℝ) :
    d*(A/√d)^3 = A^3/√d := by
  have hh := Real.sq_sqrt hd.le
  rw [div_pow,show (√d)^3 = d*√d by rw [pow_succ,hh]]
  field_simp

lemma growth (hi : 0 < strength v) (hd : 0 < d) (hT : d ≤ T)
    (hk : k*(d*(1/T)) ≤ 2) :
    (fac (3*(d*strength v/T)+d*strength v/T))^(k+1) ≤ fac (12*strength v) := by
  have ht := hd.trans_le hT
  rw [fac,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
  apply fac_le.mpr
  have h₁ : d*(1/T) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_one ht];exact hT
  push_cast
  simp only [div_eq_mul_inv] at h₁ hk ⊢
  linarith [mul_le_mul_of_nonneg_right (add_le_add hk h₁) hi.le]

lemma height (hL : 0 < L) (hd : 0 < d) (hT : 0 < T)
    (hk : 1 ≤ k*(d*(1/T))) (hh : turns L (1/d) 1 0 0 ≤ ENNReal.ofReal (2*(critical*(√d)^3))) :
    pheat L (k*(1/T)) 0 ≤ ENNReal.ofReal (2*(critical*(√d)^3)) := by
  have he : 1/d ≤ k*(1/T) := (div_le_iff₀ hd).mpr (by linarith)
  refine (pheat_zero_anti hL (one_div_pos.mpr hd) he).trans ?_
  simpa [turns,hop_self] using hh

def charge (A D : ℝ) := Cane.scale * (2*critical) * D * A^3

lemma paid (hd : 0 < d) (hA : 0 < A) (hD : 0 < D) (hb : 0 < b)
    (ha : 64*b^3 ≤ η^2/d)
    (hh : pheat L t 0 ≤ ENNReal.ofReal (2*(critical*(√d)^3))) :
    Cane.fee L t b (ENNReal.ofReal (D*(d*(A/√d)^3))) ≤ ENNReal.ofReal (charge A D*η^2) := by
  have hc := critical_pos
  have hs := Cane.scale_pos
  refine le_trans (mul_le_mul' (mul_le_mul_right hh _)
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal ha) _)) ?_
  rw [cubed hd]
  simp (disch := positivity) only [← ENNReal.ofReal_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [show (√d)^3 = d*√d by rw [pow_succ,Real.sq_sqrt hd.le]]
  unfold charge
  exact le_of_eq (by field_simp)

end Bulk.Marsh
