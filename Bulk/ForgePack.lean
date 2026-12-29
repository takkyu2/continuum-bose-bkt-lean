module

public import Bulk.InwardRate
public import Bulk.PorchPoint

/-! # Short-time heat summed over separated terminals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}


lemma twice (ht : 0 < t) (hb : 0 < b) :
    Mast.penalty t b ≤ 1024*t^2/b^4 := by
  have he := penalty (show 0 < 2*t by positivity) hb
  have hp := Mast.penalty_pos (2*t) b
  have he' : Mast.penalty t b = (Mast.penalty (2*t) b)^2/4 := by
    unfold Mast.penalty
    rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*-(b^2/(8*(2*t))) = -(b^2/(8*t)) by norm_num;ring]
    ring
  rw [he']
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le he 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

lemma packed (ht : 0 < t) (hb : 0 < b) (hl : b ≤ L)
    (hs : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X i-X l))
    (hx : ∀ i ∈ S, b ≤ torusNorm L (X i-x)) :
    ∑ i ∈ S, hop L t x (X i) ≤ ENNReal.ofReal (1024*Packing.K/b^3) := by
  have hk := Packing.K_pos
  have h (a u : ℝ) (hu : 0 < u) (ha : 0 < a) (hl' : 2*a < b) (he : a ≤ √u) :=
    sum_heat (hl'.trans_le hl) hu ha he X S
      (fun i hi l hl h => hl'.trans_le (hs i hi l hl h)) x
  rcases le_total (√t) (b/4) with h₁|h₁
  · have he := h _ _ (show 0 < 2*t by positivity) (Real.sqrt_pos.mpr ht)
      (by linarith) (Real.sqrt_le_sqrt (by linarith))
    refine le_trans (sum_le_sum fun i hi => Mast.large ht hb.le (hx i hi)) ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (twice ht hb)) he).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 1024*Packing.K*√t/b^4 := by
        conv_lhs => arg 1;arg 1;arg 2;rw [← Real.sq_sqrt ht.le]
        have := Real.sqrt_pos.mpr ht
        field_simp
      _ ≤ 1024*Packing.K*b/b^4 := by gcongr;linarith
      _ = _ := by field_simp
  simp_rw [Inward.swap L t x]
  apply le_trans (h _ _ ht (by positivity : 0 < b/4) (by linarith) h₁)
  apply ENNReal.ofReal_le_ofReal
  rw [show Packing.K / (b/4)^3 = 64*Packing.K/b^3 by ring]
  gcongr
  norm_num

end Bulk.Forge
