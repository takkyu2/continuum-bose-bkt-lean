module

public import Bulk.SurgeChernoff
public import Bulk.PinnedBound

/-! # Superlinear stretched exponential in the length of the physical box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Route Pinned Classical
open Cut Limit

variable {b m t : ℕ}

def stretch : ℝ := 23/22

lemma stretch_pos : 0 < stretch := by norm_num [stretch]

def basis (b : ℕ) (D : ℝ) := (b:ℝ)^22 * D

def quota (b m : ℕ) (D L : ℝ) := (m:ℝ) * (L / basis b D)^3 / 128

def shock (R : ℝ) := Real.exp (-(R ^ stretch / 16384))

lemma bill_small (hb : 2 ≤ b) (ht : 0 < t) :
    bill b t ≤ Real.exp (-(margin b t / 2)) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1:ℝ) ≤ b := by linarith
  have hc : ((Finset.Icc 0 (8*t)).card:ℝ) ≤ (b:ℝ)^(8*t) := by
    rw [Nat.card_Icc, Nat.sub_zero]
    exact_mod_cast le_trans (show 8*t+1 ≤ 2^(8*t) from Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb _)
  have hd : (b:ℝ)^(8*t) ≤ margin b t / 2 := by
    have hk : (16384:ℝ) ≤ (b:ℝ)^14 := by
      exact le_trans (by norm_num : (16384:ℝ) ≤ 2^14)
        (pow_le_pow_left₀ (by norm_num) hb' _)
    have h1 : (b:ℝ)^(8*t) * 16384 ≤ (b:ℝ)^(23*t) := by
      refine le_trans (mul_le_mul_of_nonneg_left hk (by positivity)) ?_
      rw [← pow_add]; exact pow_le_pow_right₀ hb1 (by omega)
    unfold margin;linarith
  have hx : ((Finset.Icc 0 (8*t)).card:ℝ) ≤ Real.exp (margin b t / 2) := by
    linarith only [hc,hd,Real.add_one_le_exp (margin b t/2)]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos (-margin b t)).le).trans ?_
  rw [← Real.exp_add, show margin b t/2 + -margin b t = -(margin b t/2) by ring]

lemma bill_extent (hb : 2 ≤ b) (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) (hr : R ≤ (b:ℝ)^(height t)) :
    bill b t ≤ shock R := by
  have h1 := Real.rpow_le_rpow hR hr stretch_pos.le
  rw [height_eq,← Real.rpow_natCast_mul (by positivity),
    show (((22*t:ℕ):ℝ) * stretch) = ((23*t:ℕ):ℝ) by unfold stretch;push_cast;ring,
    Real.rpow_natCast] at h1
  refine (bill_small hb ht).trans (Real.exp_le_exp.mpr ?_)
  unfold margin
  linarith

lemma grid_rescale {L t a A e E : ℝ} {n : ℕ} {D : Event} {K : Tag.Kernel n}
    (h : bound D L K A (A*e)) (hK : IsDominated t K)
    (ha : 0 ≤ a) (hh : a ≤ A) (he : e ≤ E) : bound D L K a (a*E) := by
  have hn := mass_nn D L hK (show ∀ π, 0 ≤ longest π from fun _ => Nat.cast_nonneg _)
  have hZ := mass_nn Set.univ L hK (fun _ => zero_le_one)
  unfold bound at h ⊢
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hZ ha)
  rcases le_total (mass D L K (fun _ => 1)) (mass Set.univ L K (fun _ => 1)*e) with h2|h2
  · linarith only [h1,hn,mul_le_mul_of_nonneg_right h2 ha]
  · linarith only [h,h1,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h2)]

end Bulk.Surge
