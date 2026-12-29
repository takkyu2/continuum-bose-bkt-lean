module

public import Bulk.ShoreEvent
public import Bulk.ShoreContract
public import Bulk.CutTilt
public import Bulk.DilateHeat
public import Bulk.CycleMark
public import Bulk.LegsBasic

/-! # Exact one-leg marginal and local volume at physical temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

open LoopBounds Fugacity

lemma scaled_return (hL : 0 < L) (hT : 0 < T) (hk : 1 ≤ k) :
    pheat L (k * (1/T)) 0 =
      ENNReal.ofReal ((Real.sqrt T)^3 * torus (Real.sqrt T*L) k) := by
  let b := Real.sqrt T
  have hb : 0 < b := Real.sqrt_pos.mpr hT
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [torus,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal
    (pheat_ne_top (mul_pos hb hL) hk' _),pheat,pheat,← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (by positivity),zero_add,zero_add]
  have h := Dilate.heat_scaled hb (t:=(k:ℝ)*(1/T)) (by positivity) (period L u)
  rw [show b^2*(↑k*(1/T)) = ↑k by unfold b;rw [Real.sq_sqrt hT.le];field_simp,
    show b • period L u = period (b*L) u by ext; simp [period,mul_assoc]] at h
  rw [h,mul_inv_cancel_left₀ (by positivity)]

def vol (L : ℝ) (f : Space → ℝ) :=
  (∫⁻ x in cell L, ENNReal.ofReal (f x)).toReal

lemma vol_nn (L : ℝ) (f : Space → ℝ) : 0 ≤ vol L f := ENNReal.toReal_nonneg

lemma of_vol (hL : 0 < L) (hf₁ : ∀ x, f x ≤ 1) :
    ENNReal.ofReal (vol L f) = ∫⁻ x in cell L, ENNReal.ofReal (f x) := by
  refine ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt
    (lintegral_mono (g:=fun _ => ENNReal.ofReal 1) (fun x => ENNReal.ofReal_le_ofReal (hf₁ x))) ?_))
  simp [setLIntegral_const,Unfold.volume_cell hL]

def price (L T : ℝ) (f : Space → ℝ) (i : ℕ) :=
  vol L f * (Real.sqrt T)^3 * torus (Real.sqrt T*L) (i+1)

lemma price_nn (L T : ℝ) (f : Space → ℝ) (i : ℕ) : 0 ≤ price L T f i :=
  mul_nonneg (mul_nonneg (vol_nn _ _) (by positivity)) (torus_nn _ _)

lemma bead_eq (hL : 0 < L) (hT : 0 < T) (hf : Measurable f) (hf₁ : ∀ x, f x ≤ 1)
    (j i : ℕ) :
    bead (cellLegs L j) (legKernel (periodicHeat L (1/T/(j+1)))) (start f) i =
    ENNReal.ofReal (price L T f i) := by
  let h := 1 / T / (j+1:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j:ℝ)*h+h = 1/T := by rw [← add_one_mul]; unfold h; field_simp
  have he := cycle_mark hL hh (Nat.succ_pos i) 0 (0:Fin (j+1)) hf.ennreal_ofReal
  rw [ht,scaled_return hL hT (Nat.succ_pos i),← of_vol hL hf₁,mul_comm,
    ← ENNReal.ofReal_mul (vol_nn _ _),← mul_assoc] at he
  rw [bead,legKernel_eq_blockKernel hL hh]
  exact he

end Bulk.Shore
