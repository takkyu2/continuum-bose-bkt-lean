module

public import Bulk.DuneParticles
public import Bulk.DuneLength

/-! # Internal energy of an inserted cycle of the selected length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ}

def factor (v : Space → ℝ≥0∞) :=
  Brook.G^4 * ((2*critical + 5*Bulk.heat 1 0)*strength v)

lemma factor_pos (hi : 0 < strength v) : 0 < factor v := by
  have := Brook.G_pos
  have := Brook.peak_pos one_pos
  have := critical_pos
  unfold factor;positivity

variable (w : Size d T Λ s q) (e : Length d T θ i)
include w e

lemma Size.cycle (hθ : 0 < θ) :
    ((i*q:ℕ):ℝ)*Bulk.heat s 0 ≤ Bulk.heat 1 0*(5*θ*d) := by
  have hs := w.pos
  have ht := w.temp
  have hd := w.density
  have hp := Real.sqrt_pos.mpr hs
  have hq : (q:ℝ) = s*T := by rw [w.time];field_simp
  have he : (√s)^3 = s*√s := by rw [pow_succ,Real.sq_sqrt hs.le]
  rw [peak hs,he,Nat.cast_mul,hq,show (i:ℝ)*(s*T)*(Bulk.heat 1 0/(s*√s)) =
    Bulk.heat 1 0*(i*T/√s) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (Brook.peak_pos one_pos).le
  rw [div_le_iff₀ hp]
  have hh : √d ≤ d*√s := by
    have ha := mul_le_mul_of_nonneg_right w.scales.1 (Real.sqrt_nonneg d)
    rw [one_mul,mul_assoc,← sq,Real.sq_sqrt hd.le,mul_comm] at ha
    exact ha
  refine e.light.trans ?_
  rw [mul_assoc (5*θ)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma Size.payment (hi : 0 < strength v) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hc : (√T)^3 ≤ θ^2*d) (hf : factor v*θ ≤ 2*δ) :
    2⁻¹ * ((i*q:ℕ) * (1/T * Brook.bill s T v (i*q))) ≤ δ*(d*(1/T))*(i*q:ℕ) := by
  have hd := w.density
  have ht := w.temp
  have hh := hc.trans (mul_le_mul_of_nonneg_right (show θ^2 ≤ θ by nlinarith) hd.le)
  have hm : Brook.bill s T v (i*q) ≤ 2*δ*d := by
    have hu := mul_le_mul_of_nonneg_right hh (add_nonneg critical_pos.le critical_pos.le)
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (add_le_add hu (w.cycle e hθ)) hi.le) (sq_nonneg (Brook.G^2))
    have hf' := mul_le_mul_of_nonneg_right hf hd.le
    unfold factor at hf'
    unfold Brook.bill;linarith
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) (by positivity)) (le_of_eq ?_)
  ring

end Bulk.Dune
