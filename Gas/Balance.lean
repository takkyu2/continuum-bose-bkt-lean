module

public import Gas.Pay
public import BoseGas2D.Gas.GridLower

/-! # From one detected seam at each position to a bound on truncated cycle length -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam
open Planar

variable {k s d n m j M : ℕ} [NeZero k] {ρ L T B p q D u : ℝ}

def unit (D : ℝ) := 1 / (512 * Real.pi * D^2)

theorem unit_pos (hD : 0 < D) : 0 < unit D := by unfold unit; positivity

theorem fee (hk : 2 ≤ k) (hL : L = k*u) (hu : 1 ≤ u) (hD : u ≤ D) (hs : 1 ≤ s) :
    8 * Real.pi * |smallAngle s| * L^2 * (unit D * √s) ≤ (k : ℝ)^2 * (1/128) := by
  have hu0 := one_pos.trans_le hu
  have hD0 := hu0.trans_le hD
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  rw [hL,smallAngle,abs_of_nonneg (by positivity),unit]
  have h : u^2 ≤ D^2 := by gcongr
  field_simp
  nlinarith

theorem balance (t : Mesh) (hL : t.L = k*u) (hu : 1 ≤ u) (hD : u ≤ D)
    (hk : 2 ≤ k) (hρ : 0 < ρ) (hv : t.v = disk ρ)
    (hN : ((n+1 : ℕ) : ℝ) ≤ 2 * ρ * t.L^2)
    (hB : 1 ≤ B) (hb : cost t.T B * Disk.insertionCost ρ t.T 2 ≤ 1/2)
    (hd : d ≤ k/2) (hs : 1 ≤ s)
    (hg : ∀ f : Vertex k, ENNReal.ofReal (1/128) * gridPart t.v t.L t.T t.m t.j (n+1) ≤
      t.total (n+1) (payment u (smallAngle s) d f)) :
    ENNReal.ofReal (unit D * √s) * t.partition (n+1) ≤ t.priced ρ B d n := by
  have hL1 : 1 ≤ t.L := by
    rw [hL]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ k)) hu
  have he : gridPart t.v t.L t.T t.m t.j (n+1) = t.partition (n+1) :=
    part_planeLegs_eq t.v t.hv t.hL t.pos t.m t.j (n+1)
  have hh := (sum_le_sum fun f _ => hg f).trans
    (t.upper hL hu hL1 hρ hv hN hB hb (hd.trans (Nat.div_le_self _ _)) (smallAngle s))
  have hcard : Fintype.card (Vertex k) = k^2 := by simp [Vertex,ZMod.card,pow_two]
  rw [sum_const,card_univ,hcard,nsmul_eq_mul,he,← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.pi * |smallAngle s|)] at hh
  have hp : 0 < 8 * Real.pi * |smallAngle s| * t.L^2 := by
    have hc : 0 < (s:ℝ) := by exact_mod_cast hs
    have := t.hL
    unfold smallAngle
    positivity
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ← mul_assoc,← ENNReal.ofReal_mul hp.le]
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (fee hk hL hu hD hs)) _) hh

end BoseGas2D.Gas.Seam
