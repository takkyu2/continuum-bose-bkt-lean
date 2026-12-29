module

public import Bulk.ShoreLimit
public import Bulk.BathPhysical

/-! # The exponential upper tail in the finite-volume continuum gas -/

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

open Fugacity

lemma den_cap (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hz : ∀ j, j+1 ≤ n → den v L T j / den v L T (j+1) ≤ Real.exp q)
    (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i ≤ k) :
    ENNReal.ofReal (den v L T (k-i)) ≤ ENNReal.ofReal (Real.exp (q*i)) *
      ENNReal.ofReal (den v L T k) := by
  have h : ∀ j, 0 < den v L T j := Tag.partition_pos hv hL hT
  rw [← ENNReal.ofReal_mul (by positivity),mul_comm q,Real.exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (h k)).mp
    (block_cap h hi (fun j hj => hz _ (by omega))))

lemma good_peel {y : ℕ → ℝ → ℝ} {z : ℝ} (h : good B n P a y z)
    (hP : ∀ i, 0 ≤ P i) (hy : ∀ k b, 0 ≤ y k b) :
    ENNReal.ofReal a * ENNReal.ofReal (y n a) ≤
      ∑ i ∈ range (min n B), ENNReal.ofReal (P i) *
        ENNReal.ofReal (y (n-(i+1)) (a-((i+1:ℕ):ℝ))) := by
  have hh := ENNReal.ofReal_le_ofReal h.2
  rw [ENNReal.ofReal_mul (le_max_right _ _),show ENNReal.ofReal (max a 0) =
    ENNReal.ofReal a by simp,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (hP i) (hy _ _))] at hh
  simp_rw [ENNReal.ofReal_mul (hP _)] at hh
  exact hh

theorem bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hp : ∀ x u, f (x+period L u) = f x)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hs : ∑ i ∈ range B, price L T f i * Real.exp ((q+t)*((i+1:ℕ):ℝ)) ≤ b)
    (hz : ∀ j, j+1 ≤ n → den v L T j / den v L T (j+1) ≤ Real.exp q)
    (a : ℝ) :
    num v L T B f n a / den v L T n ≤ Real.exp (t*(b-a)) := by
  have hn := continuum hv hL hT hf hp hf₀ hf₁ B
  have hY (k : ℕ) (y : ℝ) : 0 ≤ num v L T B f k y :=
    event_nn hf (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT))
  have hu := contract (Y:=fun k y => ENNReal.ofReal (num v L T B f k y))
    (Z:=fun k => ENNReal.ofReal (den v L T k)) ht hb (price_nn L T f) hs
    (fun k _ y => ENNReal.ofReal_le_ofReal (hn k y).1)
    (fun k _ y => good_peel (hn k y) (price_nn L T f) hY) (den_cap hv hL hT hz) a
  have h : 0 < den v L T n := Tag.partition_pos hv hL hT _
  rw [← ENNReal.ofReal_mul (by positivity)] at hu
  exact (div_le_iff₀ h).mpr ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu)

end Bulk.Shore
