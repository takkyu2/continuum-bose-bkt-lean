module

public import Bulk.ScanRotate
public import Bulk.ScanTotal

/-! # An exponential cost per failed box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {θ μ : ℝ} {U : Finset (Box k)} {f : Fee L r}

lemma many_le (W : Fin n → Arm r) (he : event f U A (θ*μ) W) :
    2 * (θ / 54 * (μ*U.card)) ≤
    burden f U A W + burden f U A (W ∘ Fin.revPerm) := by
  have hb : ∑ _ ∈ U, θ*μ ≤ ∑ x ∈ U, ((failed f A W x).card:ℝ) := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  linarith [count f U A W]

lemma grow (U : Finset (Box k)) : ((boxNear 1 U).card : ℝ) ≤ 27 * U.card := by
  have he := FieldBound.card_boxNear_le 1 U
  exact_mod_cast (show (boxNear 1 U).card ≤ 27 * U.card by omega)

lemma exponential (hU : U.Nonempty) (hθ : 0 < θ) (hρ : 0 < ρ) (hs : 1 ≤ s) :
    2 * (Real.exp (-(θ/54*(ρ*s^3*U.card))) *
      (2 * Real.exp (2*(θ/6000)*(ρ*(boxNear 1 U).card*s^3)))) ≤
    (4 * Real.exp (-(θ/110 * ρ))) ^ U.card := by
  have hn : (1:ℝ) ≤ U.card := by exact_mod_cast hU.card_pos
  have h₀ : 0 ≤ s := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (grow U) (by positivity : 0 ≤ θ*ρ*s^3)
  have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hs)
    (by positivity : 0 ≤ θ*ρ*U.card)
  rw [mul_left_comm (Real.exp _) 2, ← mul_assoc, show 2*(2:ℝ)=4 by norm_num, ← Real.exp_add,
    mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul (le_self_pow₀ (by norm_num) hU.card_pos.ne') (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by positivity)
  linarith [show 0 ≤ θ*ρ*(U.card:ℝ) by positivity]

theorem tail (hU : U.Nonempty) (hθ : 0 < θ) (hρ : 0 < ρ) (hs : 1 ≤ L/k)
    (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (a : ℕ) (ha : a+r ≤ j)
    (hm : gridMean v L T m (fun W : Legs n j => score (takeEnds (alert f U A))
      (segment a r W)) ≤ ENNReal.ofReal (2 * Real.exp (2*(θ/6000)*
        (ρ*(boxNear 1 U).card * (L/k)^3)))) :
    ∀ t, t+r ≤ j → gridMean v L T m (fun W : Legs n j =>
      if event f U A (θ*(ρ*(L/k)^3)) (segment t r W) then 1 else 0) ≤
      ENNReal.ofReal ((4 * Real.exp (-(θ/110 * ρ))) ^ U.card) := by
  intro t ht
  rw [rotate f _ _ U hv hL hT m n t ht, ← rotate f _ _ U hv hL hT m n a ha]
  have hF : Measurable (fun W : Legs n j => burden f U A (segment a r W)) :=
    (measurable_total (adapted_alert f U A)).comp (meas_segment a)
  refine (two_tails hv hL hT hF (by positivity : 0 ≤ 2 * Real.exp (2*(θ/6000)*
    (ρ*(boxNear 1 U).card * (L/k)^3))) (fun W he => many_le (f:=f) (U:=U) (A:=A) _ he) hm).trans
      (ENNReal.ofReal_le_ofReal (exponential hU hθ hρ hs))

end Bulk.Scan
