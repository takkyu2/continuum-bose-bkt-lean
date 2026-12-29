module

public import Gas.Covariant

/-! # A single midpoint and two spatial moments -/

public section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Gauge
open RareArms

lemma cross (x y : ℝ≥0∞) : x*y ≤ x*x + y*y := by
  rcases le_total x y with h|h
  · exact le_add_left (mul_le_mul_left h _)
  exact le_add_right (mul_le_mul_right h _)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {n : ℕ}
  {A M B : ConfKer ν n} {g : (Fin n → Y) → ℝ}

lemma mark (h : Related g M A) (hg : ∀ π : Equiv.Perm (Fin n), ∀ X, g (X ∘ π) = g X)
    (X Z : Fin n → Y) :
    E (g X - g Z) * avg (A*A) X Z ≤ line M X + line (star M) Z := by
  rw [avg_mul,← lintegral_const_mul' _ _ (E_fin _),line,line]
  have hm : Measurable (fun U => avg M X U) := measurable_avg M measurable_const measurable_id
  have hm2 : Measurable fun U => avg M X U * avg M X U := hm.mul hm
  rw [← lintegral_add_left hm2]
  refine lintegral_mono fun U => ?_
  rw [avg_star, h.average hg X U, h.average hg U Z,
    show g X - g Z = (g X-g U)+(g U-g Z) by ring,E_add,
    mul_mul_mul_comm]
  exact cross _ _

lemma marked_moment (h : Related g M A) (hd : Related (fun X => 2*g X) B A)
    (hg : ∀ π : Equiv.Perm (Fin n), ∀ X, g (X ∘ π) = g X)
    (hr : ∀ X Z, avg A X Z ≤ 2 * avg A Z X)
    (X : Fin n → Y) (q w : ℝ≥0∞) (hq : q ≠ ⊤) (hw : w ≠ ⊤) :
    q*w*line M X ≤ 2*w^2 * avg (A*A) X X + q^2*line B X := by
  rw [line,line,avg_mul, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hq hw),
    ← lintegral_const_mul' _ _ (by finiteness : (2:ℝ≥0∞)*w^2 ≠ ⊤),
    ← lintegral_const_mul' _ _ (by finiteness : q^2 ≠ ⊤)]
  have hm : Measurable (fun U => avg A X U * avg A U X) :=
    (measurable_avg A measurable_const measurable_id).mul (measurable_avg A measurable_id measurable_const)
  rw [← lintegral_add_left (hm.const_mul _)]
  refine lintegral_mono fun Z => ?_
  have he : avg M X Z * avg M X Z = avg A X Z * avg B X Z := by
    rw [h.average hg,hd.average (fun π U => by rw [hg]),mul_mul_mul_comm,← E_add,
      show (g X - g Z)+(g X-g Z) = 2*g X-2*g Z by ring]
    ring
  rw [he]
  calc _ = (w * avg A X Z) * (q * avg B X Z) := by ring
    _ ≤ _ := cross _ _
    _ ≤ _ := by
      refine add_le_add ?_ (le_of_eq (by ring))
      calc _ ≤ (w * avg A X Z) * (w * (2 * avg A Z X)) :=
            mul_le_mul_right (mul_le_mul_right (hr X Z) w) _
        _ = _ := by ring

lemma Related.opposite (h : Related g M A) : Related (fun X => -g X) (star M) (star A) := by
  intro X Z
  rw [star_val,star_val,h,show -g X - -g Z = g Z - g X by ring]

lemma marked_opposite (h : Related g M A) (hd : Related (fun X => 2*g X) B A)
    (hg : ∀ π : Equiv.Perm (Fin n), ∀ X, g (X ∘ π) = g X)
    (hr : ∀ X Z, avg A X Z ≤ 2 * avg A Z X)
    (X : Fin n → Y) (q w : ℝ≥0∞) (hq : q ≠ ⊤) (hw : w ≠ ⊤) :
    q*w*line (star M) X ≤ 2*w^2 * avg (A*A) X X + q^2*line (star B) X := by
  have hd' := hd.opposite
  simp only [← mul_neg] at hd'
  have ho := marked_moment h.opposite hd' (fun π U => by rw [hg])
    (fun U Z => by rw [avg_star,avg_star]; exact hr Z U) X q w hq hw
  rwa [← star_mul,avg_star] at ho

end BoseGas2D.Gas.Gauge
