module

public import Bulk.ReturnsCharge
public import Bulk.CabinCube

/-! # Small separation losses up to the full critical density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Returns
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open Marsh
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

def rate (I C F η : ℝ) :=
  Real.exp (12*I) * ((4*C*η^2 + 8*C*η^2) + (F*η+η)*(2*C))

lemma choose (I C F : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ rate I C F η ≤ ε := by
  have hh : Tendsto (rate I C F) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (rate I C F) := by unfold rate;fun_prop
    simpa [ContinuousWithinAt,rate] using hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
  exact (eventually_mem_nhdsWithin.and
    ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
      (hh.eventually (ge_mem_nhds he)))).exists

lemma bill_bound {I F : ℝ} (hd : 0 < d) (hR : 0 < R) (hC : 0 < C)
    (hF : 0 < F) (hη : 0 < η) (hM : 0 ≤ M) (he : rate I C F η ≤ ε)
    (hx : (fac x)^(k+1) ≤ fac (12*I))
    (ht : turns L t k 0 0 ≤ ENNReal.ofReal (2*d))
    (ha : 64*b^3 ≤ η^2/d)
    {J : ℝ≥0∞} (hh : J ≤ ENNReal.ofReal (F*η^2)) :
    bill L t k (fac x) 1
      (ENNReal.ofReal (64*b^3) * ENNReal.ofReal (2*(C*(M*(d*R^3))))) (ENNReal.ofReal (64*b^3)) J
      (ENNReal.ofReal (2*(C*(M*(d*R^3))))) (ENNReal.ofReal (1/η)) (ENNReal.ofReal η) ≤
    ENNReal.ofReal (ε*(M*(d*R^3))) := by
  unfold Pond.bill
  have ha' := ENNReal.ofReal_le_ofReal ha
  refine le_trans (mul_le_mul' hx (add_le_add (add_le_add (mul_le_mul' (mul_le_mul_left ha' _)
    (mul_le_mul_left ht 1)) (mul_le_mul' ht (mul_le_mul_right (mul_le_mul_left ha' _) _)))
    (mul_le_mul_left (add_le_add (mul_le_mul_right hh _) le_rfl) _))) ?_
  rw [mul_one,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,fac]
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ M*(d*R^3)))
  unfold rate
  field_simp
  ring

lemma cost (L : ℝ) (hi : 0 < strength v) (hd : 0 < d) (hT : d ≤ T) (hA : 0 < A)
    (hC : 0 < C) (hD : 0 < D) (hb : 0 < b) (hη : 0 < η)
    (he : rate (strength v) C (charge A D) η ≤ ε)
    (hk : k*(d*(1/T)) ≤ 2)
    (ht : turns L (1/T) k 0 0 ≤ ENNReal.ofReal (2*d))
    (ha : 64*b^3 ≤ η^2/d)
    (hp : pheat L (k*(1/T)) 0 ≤ ENNReal.ofReal (2*(critical*(√d)^3))) (m : ℕ) :
    let R := A/√d
    bill L (1/T) k (fac (3*(d*strength v/T)+d*strength v/T)) 1
      (ENNReal.ofReal (64*b^3) * ENNReal.ofReal (2*(C*(m*(d*R^3))))) (ENNReal.ofReal (64*b^3))
      (Cane.fee L (k*(1/T)) b (ENNReal.ofReal (D*(d*R^3))))
      (ENNReal.ofReal (2*(C*(m*(d*R^3))))) (ENNReal.ofReal (1/η)) (ENNReal.ofReal η) ≤
      ENNReal.ofReal (ε*(m*(d*R^3))) := by
  have hc := critical_pos
  have hs := Cane.scale_pos
  have hf : 0 < charge A D := by unfold charge;positivity
  exact bill_bound hd (by positivity) hC hf hη (by positivity) he
    (growth hi hd hT hk) ht ha (paid hd hA hD hb ha hp)


lemma small_ratio {a : ℝ} (ha : 0 < a) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d T : ℝ}, 0 < d → d ≤ d₀ → 0 < T →
      critical*(√T)^3 ≤ d → T ≤ a*√d := by
  have hc := critical_pos
  obtain ⟨d₀,h₀,hs⟩ := Cabin.small_cube (show 0 < (1/critical)^2 by positivity) ha
  refine ⟨d₀,h₀,?_⟩
  intro d T hd hd' ht hh
  have h := hs hd hd' (one_div_pos.mpr hd) (by rw [one_div_mul_cancel hd.ne'])
    (Cabin.thermal_cube ht hd (show 0 < 1/critical by positivity)
      (by rw [one_div,inv_mul_eq_div,le_div_iff₀' hc];exact hh))
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,← mul_div_assoc,mul_one] at h
  exact (div_le_iff₀ (by positivity)).mp h

lemma fit (hd : 0 < d) (hT : 0 < T) (hA : 4 ≤ A) (he : 0 < ε)
    (ht : T ≤ ε/2 * √d) (hk : k*(d*(1/T)) ≤ 2) (hm : 0 < m) :
    (k:ℝ) ≤ ε*(m*(d*(A/√d)^3)) := by
  have h₄ : k*d ≤ 2*T := by
    rw [show k*(d*(1/T))=k*d/T by ring] at hk
    exact (div_le_iff₀ hT).mp hk
  rw [cubed hd,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₅ : k*√d ≤ ε := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hd)
    rw [mul_assoc,← sq,Real.sq_sqrt hd.le];linarith
  rw [← mul_assoc ε]
  exact h₅.trans (le_trans (le_mul_of_one_le_right he.le (by exact_mod_cast hm : (1:ℝ) ≤ m))
    (le_mul_of_one_le_right (by positivity : 0 ≤ ε*m) (one_le_pow₀ (n:=3) (by linarith : 1 ≤ A))))

end Bulk.Returns
