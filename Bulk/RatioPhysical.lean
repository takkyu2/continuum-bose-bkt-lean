module

public import Bulk.RatioPoly
public import Bulk.TagUpper
public import Bulk.LegsBasic

/-! # The price of a one-cycle in physical variables -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Filter Topology Tag LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T d D z : ℝ} {n m j : ℕ}

def rate (v : Space → ℝ≥0∞) (d T : ℝ) :=
  (4*Real.pi*(1/T))^(-(3/2:ℝ)) * Real.exp (-(d*strength v/T))

def charge (v : Space → ℝ≥0∞) (T : ℝ) :=
  prefactor T * (1/T * strength v)

theorem rate_pos (v : Space → ℝ≥0∞) (d : ℝ) (hT : 0 < T) : 0 < rate v d T := by
  unfold rate;positivity

theorem charge_nn (v : Space → ℝ≥0∞) (hT : 0 < T) : 0 ≤ charge v T :=
  mul_nonneg (prefactor_pos hT).le (mul_nonneg (by positivity) (strength_nn _))

lemma floor (hL : 0 < L) (hT : 0 < T) (hn : (n:ℝ) ≤ d*L^3) :
    ENNReal.ofReal (rate v d T * L^3) ≤ ENNReal.ofReal (L^3) * pheat L (1/T) 0 *
      ENNReal.ofReal (Real.exp (-(n*(1/T*strength v/L^3)))) := by
  have hu := strength_nn v
  rw [mul_comm,rate,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),← mul_assoc]
  refine mul_le_mul' (mul_le_mul_right le_pheat_zero _) (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  field_simp

lemma roof (v : Space → ℝ≥0∞) (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hT : 0 < T) :
    ENNReal.ofReal (L^3) * pheat L (1/T) 0 * ENNReal.ofReal (1/T * strength v / L^3) ≤
      ENNReal.ofReal (charge v T) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have ht := prefactor_pos hT
  refine (mul_le_mul_left (mul_le_mul_right (heat_bound hL hT le_rfl) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),charge]
  congr 1
  field_simp

lemma grid (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : ((n+1:ℕ):ℝ) ≤ d*L^3) (m j : ℕ) (a : ℝ) :
    let z := rate v d T * L^3
    ENNReal.ofReal (2*a) * torusPart v L T m j (n+1) ≤
      torusPart v L T m j n + ENNReal.ofReal (1/z) * torusPart v L T m j (n+1) +
      ENNReal.ofReal (a^2*(1+charge v T/z)) * torusPart v L T m j (n+2) := by
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  let h := 1/T/((j:ℝ)+1)
  have hh : 0 < h := by unfold h;positivity
  have ht : (j:ℝ)*h+h = 1/T := by rw [← add_one_mul];unfold h;field_simp
  let M := BoseGas2D.Gas.LoopBounds.blockKernel (hop L h) (m:=j+1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have hm : (∫⁻ w, M w w ∂cellLegs L j) = ENNReal.ofReal (L^3) * pheat L (1/T) 0 := by
    rw [closed_mass hl hh,ht]
  have hf : (∫⁻ w, M w w ∂cellLegs L j) ≠ ∞ := by
    rw [hm];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pheat_ne_top hl (by positivity) _)
  have hE := measurable_legEnergy hv.measurable L h m j
  have h0 := legEnergy_nonneg v L hh.le m (j:=j)
  have ha := interaction_average hv hl hh m (j:=j)
  dsimp only
  unfold torusPart
  rw [legKernel_eq_blockKernel hl hh]
  refine quadratic (ν:=cellLegs L j) hM hE (legEnergy_comm _ _ _ m)
    (mul_pos (rate_pos v d hT) (by positivity)) (charge_nn v hT) n ?_ ?_ a
  · intro p u
    refine (budget_change hM hE h0 ha p u).trans (add_le_add le_rfl ?_)
    change (∫⁻ w, M w w ∂cellLegs L j) * _ ≤ _
    rw [hm,ht]
    exact roof v hL hT
  intro p
  refine ⟨?_,budget_finite h0 hf p⟩
  refine le_trans ?_ (budget_lower hM hE h0 hf
    (div_nonneg (mul_nonneg (by positivity) (strength_nn v)) (by positivity)) ha (n+1) p)
  rw [hm,ht]
  exact floor hl hT hn

end Bulk.AddOne
