module

public import Gas.Probe
public import BoseGas2D.Gas.ChoiceCoins

/-!
# A common loss for conditioning the coins and the unlabelled cut

Only the concrete square and circular losses will be used. Minimization
over a divergence sector is done before integrating any positions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace BoseGas2D.Gas

open Planar Phase

theorem Phase.flux_add {N : ℕ} [NeZero N] (z : Plane) (X Y : Edge N → ℤ) :
    flux z (X + Y) = flux z X + flux z Y := by
  simp [flux,mul_add,sum_add_distrib]

structure Test (M : ℕ) where
  z : Plane
  jump : ∀ {N : ℕ} [NeZero N], Vertex N → Vertex N → ℝ
  still : ∀ {N : ℕ} [NeZero N] (x : Vertex N), jump x x = 0
  pay : ℝ → ℝ
  meas : Measurable pay
  nonneg : ∀ r, 0 ≤ pay r
  zero : pay 0 = 0
  minimum : ∀ {X : Type} (S : Finset X) (H : X → ℝ), ∃ a : ℝ,
    ∀ b, ∑ x ∈ S, pay (H x - a) ≤ ∑ x ∈ S, pay (H x - b)
  budget : ∀ {N : ℕ} [NeZero N], Mask N → ℝ
  pos : ∀ {N : ℕ} [NeZero N] (m : Mask N), 0 ≤ budget m
  valid : ∀ {N : ℕ} [NeZero N] (m : Mask N) (g : (Vertex N → ℤ) → ℝ),
    Fintype.card (Coins N M) * budget m ≤
      ∑ l : Coins N M, pay (flux z (current m l) +
        lineSum (fun e => jump e.1 (target e)) (current m l) - g (divergence (current m l)))

namespace Test

variable {N M : ℕ} [NeZero N] (obs : Test M)

def marked (e : Edge N) := obs.jump e.1 (target e)

def signal (X : Edge N → ℤ) : ℝ := flux obs.z X + lineSum obs.marked X

theorem signal_add (X Y : Edge N → ℤ) :
    obs.signal (X + Y) = obs.signal X + obs.signal Y := by
  simp [signal,flux_add,lineSum,mul_add,sum_add_distrib]
  ring

def coord (x : Plane) : ℝ := obs.z 0 * x 0 + obs.z 1 * x 1

@[fun_prop] theorem measurable_coord : Measurable obs.coord := by unfold coord; fun_prop

@[fun_prop] theorem measurable_pay : Measurable obs.pay := obs.meas

theorem erased : obs.budget (N := N) (fun _ => true) = 0 := by
  have h := obs.valid (N := N) (fun _ => true) fun _ => 0
  simp only [flux, lineSum, current, zero_add, if_true, Int.cast_zero, mul_zero, sum_const_zero, sub_zero,
    obs.zero] at h
  have hp : (0 : ℝ) < Fintype.card (Coins N M) := Currents.total_pos
  exact le_antisymm (nonpos_of_mul_nonpos_right h hp) (obs.pos _)

def horizontal (M : ℕ) : Test M where
  z := WithLp.toLp 2 ![1,0]
  jump _ _ := 0
  still _ := rfl
  pay r := r ^ 2
  meas := by fun_prop
  nonneg := sq_nonneg
  zero := by norm_num
  minimum S H := ⟨_,Choice.sum_sq_sub_mean_le S H⟩
  budget := condVariance M
  pos m := by unfold condVariance coinMean; positivity
  valid := by
    intro n _ m g
    have h : step (WithLp.toLp 2 ![1,0]) = twist n := by
      funext e
      unfold step twist
      cases e.2 <;> simp
    simpa only [flux,h,currentTransport,lineSum,zero_mul,sum_const_zero,add_zero] using Choice.condVariance_mul_le (M := M) m g

theorem horizontal_coord (M : ℕ) (x : Plane) : (horizontal M).coord x = x 0 := by
  simp [coord,horizontal]

end Test
end BoseGas2D.Gas
