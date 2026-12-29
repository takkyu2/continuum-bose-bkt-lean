module

public import Bulk.AgateGrid
public import Bulk.BrightArms

/-! # Choice of the two arms inside the conditional comparison -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}

variable {Y : Picks} [NeZero k] [NeZero n] {ζ : ℝ}

set_option maxHeartbeats 480000 in
theorem arms (E : Event) (h : Tuned Y b (portion B) δ c C)
    (hS : Sieve.Fine b Y.p) (hl : l ≠ 0) (hl' : 1 ≤ Y.p*2^l) (hm : 8*D ≤ δ*(ρ*s^3))
    (hB : 1 ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hD : 0 < D) (hc : 4*c ≤ δ)
    (hθ : 0 ≤ θ) (ht : θ ≤ Iris.rate D δ) (ht' : θ ≤ Y.p/4)
    (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hn : ρ*(k*s)^3/2 ≤ n) (hk : b^l = k) (hs : 1 ≤ s) (hz : ζ ≤ 1)
    (hcharge : Y.K * loss B ζ ≤ δ*(32*portion B)) (hμ : Y.a ≤ ρ*s^3)
    (ha : ArmScale false v k s (1/T/((J:ℝ)+1)) ζ B ε η m j)
    (hex : ∀ G : Finset (Fin n),
      ∃ U, IsExpansion v (k*s) (1/T/((J:ℝ)+1)) m s ζ Y.K (Y.p/16) (j:=j) G U)
    (h2 : Iris.Tail v (k*s) T ρ D m n k J)
    (hf :
      let X := model v k s (1/T/((J:ℝ)+1)) ζ B (Y.a/(ρ*s^3)) m Y.K Y.M
      letI : NeZero X.N := inferInstanceAs (NeZero k)
      Fair X ρ T c C θ n hj) :
    Quartz.wins E (k*s) (gridKernel (ι := Fin n) (energy v (k*s) m) (1/T/((J:ℝ)+1)) J)
      (Y.p/4*vol b l) (target δ n) := by
  let X := model v k s (1/T/((J:ℝ)+1)) ζ B (Y.a/(ρ*s^3)) m Y.K Y.M
  have : NeZero X.N := inferInstanceAs (NeZero k)
  have hN : 20 < (k:ℝ) := by exact_mod_cast (show 20 < k by have := ha.cells;omega)
  have hwide : 20*s < X.L := mul_lt_mul_of_pos_right hN ha.side
  have hr := portion_pos hB
  have room : Room X B :=
    ⟨hs,hwide,ha.guard,hz,hcharge.trans (show δ*(32*portion B) ≤ 2*(portion B) by
      linarith only [mul_le_mul_of_nonneg_right hd' hr.le,hr])⟩
  have g : Good X B j :=
    ⟨⟨hB,ha.side,ha.step,ha.time_lower,ha.time_upper,rfl⟩,.inr room,rfl⟩
  choose W hw using hex
  exact grid (X:=X) (W:=W) E h hS hl hl' hm hr (portion_le B) hd hd' hD hc hθ ht ht' hv hρ hT hj rfl
    hn g room hcharge hk rfl rfl rfl rfl hμ hw h2 hf

end Bulk.Agate
