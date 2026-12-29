module

public import Bulk.TwistMask
public import Bulk.PieceBoundsMask

/-! # Reuse one worst masking cost by a geometric series -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic Bulk.Vector
variable {N : ℕ} [NeZero N] {p : ℝ} {z : Space} {d : Fin 3}

def price (M b : ℕ) (p : ℝ) (F : Finset (Vertex N)) (z : Space) (d : Fin 3) : ℝ :=
  worstMean p F (Vector.charge M b z d)

lemma price_nn (hp : 0 ≤ p) (hz : |z d| ≤ 1/2) (M b : ℕ) (F : Finset (Vertex N)) :
    0 ≤ price M b p F z d := by
  refine le_csInf (FlagMix.nonempty_means hp F _) ?_
  rintro _ ⟨μ,_,rfl⟩
  exact integral_nonneg fun m => (charge_bounds hz M b m).1

lemma left_nn (hp : 0 ≤ p) (hz : |z d| ≤ 1/2) (M b : ℕ) (F : Finset (Vertex N)) :
    0 ≤ 1-price M b p F z d := by
  have hr := (rate_bounds (show |pole z d 0| ≤ 1/2 by simpa using hz)).1
  exact sub_nonneg.mpr ((cap hp F M b hz).trans (sub_le_self _ (pow_nonneg hr _)))

lemma univ_price (hz : |z d| ≤ 1/2) (M b : ℕ) (p : ℝ) :
    price M b p (Finset.univ : Finset (Vertex N)) z d ≤ 0 :=
  PieceBounds.worstMean_univ_le p (fun m => (charge_bounds hz M b m).1)
    (angular M b z d hz).erased

lemma price_scale (hp : 0 ≤ p) (hz : |z d| ≤ 1/2) (M : ℕ) (b : ℕ)
    (F : Finset (Vertex N)) :
    price M b p F z d ≤ (∑ i ∈ Finset.range b, (rate (pole z d) ^ (N/2))^i) *
      price M 1 p F z d := by
  let x := rate (pole z d) ^ (N/2)
  let S := ∑ i ∈ Finset.range b, x^i
  have hx : 0 ≤ x := pow_nonneg
    (rate_bounds (show |pole z d 0| ≤ 1/2 by simpa using hz)).1 _
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => pow_nonneg hx _
  have he : Vector.charge M b z d = fun m : Mask N => S * Vector.charge M 1 z d m := by
    funext m
    unfold Vector.charge
    split
    · rw [Nat.one_mul,Nat.mul_comm b,pow_mul]
      exact (geom_sum_mul_neg x b).symm
    simp
  have hi (μ : Measure (Mask N)) (hm : IsFlagLaw p F μ) :
      price M b p F z d ≤ S * ∫ m, Vector.charge M 1 z d m ∂μ := by
    rw [← integral_const_mul,← he]
    exact PieceBounds.worstMean_le (fun m => (charge_bounds hz M b m).1) hm
  rcases hs.eq_or_lt with hS|hS
  · have ht := hi _ (FlagMix.isFlagLaw_dirac hp F)
    change _ ≤ S * _
    simpa [← hS] using ht
  change _ ≤ S * _
  rw [mul_comm,← div_le_iff₀ hS]
  refine le_csInf (FlagMix.nonempty_means hp F _) ?_
  rintro _ ⟨μ,hμ,rfl⟩
  rw [div_le_iff₀ hS,mul_comm]
  exact hi μ hμ

lemma price_pow (hp : 0 ≤ p) (hz : |z d| ≤ 1/2) (M b : ℕ)
    (F : Finset (Vertex N)) :
    (1 - price M 1 p F z d)^b ≤ 1 - price M b p F z d := by
  let x := rate (pole z d) ^ (N/2)
  let c := price M 1 p F z d
  have hc := price_nn hp hz M 1 F
  have hx : 0 ≤ x := pow_nonneg
    (rate_bounds (show |pole z d 0| ≤ 1/2 by simpa using hz)).1 _
  have hxc : x ≤ 1 - c := by
    have h1 : c ≤ 1-x := by simpa only [Nat.one_mul,price,c,x] using cap hp F M 1 hz
    linarith
  have hle : price M b p F z d ≤ 1 - (1-c)^b := by
    refine (price_scale hp hz M b F).trans ?_
    rw [← geom_sum_mul_neg,sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hx hxc i) hc
  change (1-c)^b ≤ _
  linarith

end Bulk.Batch
