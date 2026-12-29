module

public import Bulk.ManyBox
public import Bulk.PinnedPackedArms

/-! # Rank statistics — The geometric estimate at the chosen common arm length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open MeasureTheory Set Classical Block Route Survive Turn Pinned
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

variable {N l K M : ℕ} [NeZero N] [NeZero n] {v : Space → ℝ≥0∞}
    {s r B α D : ℝ}

theorem short_grid (hc : Calibrated b m) (hv : IsRepulsive v)
    (hp : 0 < p) (hc' : ∀ t ≥ k, ProgramR zRank b m t ∧ Sound b t p)
    (ht : Tail m (4*M) (min (lowerConst B/8) 1 / 8) p)
    (hB : 1 ≤ B)
    {ε η : ℝ}
    (hex : ∀ G : Finset (Fin n),
      ∃ U, IsExpansion v (N * s) (1/T/((J:ℝ)+1)) l s r K (p/16) (j := j) G U)
    (ha : ArmScale false v N s (1/T/((J:ℝ)+1)) r B ε η l j)
    (hc₀ : (K:ℝ) * loss B r ≤ 2 * (min (lowerConst B / 8) 1 / 8))
    (hs₀ : 1 ≤ s) (hr : r ≤ 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hf : ∀ V : Finset (Vertex N),
      gridMean v (N*s) T l (fun w : Legs n J =>
        flagBound v N s (1/T/((J:ℝ)+1)) r (1/4/2) α (p/4) l K M V
          (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
          fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (p^V.card))
    (hs : s ≤ D) (hlarge : (b:ℝ)^(height k) * D ≤ N*s) :
    ∀ E : Event, rankBound zRank E (N*s) (gridKernel (ι := Fin n) (energy v (N*s) l)
      (1/T/((J:ℝ)+1)) J) (quota b m D (N*s)) (quota b m D (N*s) * shock (N*s/basis b D)) := by
  let Y : Par := ⟨v,N,s,1/T/((J:ℝ)+1),r,1/4,lowerConst B,α,l,K,M⟩
  have hN : 20 < (N:ℝ) := by exact_mod_cast (show 20 < N by have := ha.cells;omega)
  have hwide : 20*s < Y.L := mul_lt_mul_of_pos_right hN ha.side
  have g : Good Y B j :=
    ⟨⟨hB,ha.side,ha.step,ha.time_lower,ha.time_upper,rfl⟩,
      .inr ⟨hs₀,hwide,ha.guard,hr,hc₀⟩,rfl⟩
  choose W hw using hex
  have : NeZero Y.N := inferInstanceAs (NeZero N)
  exact inscribe (X := Y) (W := W) hc g hv hp hc'
    (by rw [Turn.rate,ite_eq_right (show Y.r₀ ≠ -1 by change r ≠ -1;linarith [ha.guard])];exact ht)
    hw hα hα' hT hj rfl le_rfl hf hs hlarge

end Bulk.Many
