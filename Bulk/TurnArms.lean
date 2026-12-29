module

public import Bulk.TurnGrid
public import Bulk.SurviveIntegral

/-! # Using the exact expansion with an inactive auxiliary guard -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


variable {N l K M : ℕ} [NeZero N] [NeZero n] {v : Space → ℝ≥0∞}
    {s r B α D : ℝ}

theorem arm_grid (hc : Calibrated b m) (hv : IsRepulsive v)
    (hp : 0 < p) (hc' : (b:ℝ)^6 * (2*p) ≤ 1/8)
    (ht : Tail m (4*M) (min (lowerConst B/8) 1) p)
    (hB : 1 ≤ B)
    (ha : IsArmScale v N s (1/T/((J:ℝ)+1)) r B 1 (armTolerance K (p/16)) l j)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hf : ∀ V : Finset (Vertex N),
      gridMean v (N*s) T l (fun w : Legs n J =>
        flagBound v N s (1/T/((J:ℝ)+1)) r (1/4/2) α (p/4) l K M V
          (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
          fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (p^V.card))
    (hs : s ≤ D) :
    Tag.z v (N*s) T l J (n := n) (fun _ => base b m D (N*s)) ≤
      Tag.z v (N*s) T l J (n := n) longest := by
  let Y : Par := ⟨v,N,s,1/T/((J:ℝ)+1),-1,1/4,lowerConst B,α,l,K,M⟩
  have g : Good Y B j :=
    ⟨⟨hB,ha.side,ha.step,ha.time_lower,ha.time_upper,rfl⟩,.inl rfl,rfl⟩
  obtain ⟨η,_,he,hex⟩ := exists_isExpansion_at (-1) K (p/16) (by positivity)
  rw [he] at hex
  choose W hw using hex v N n l j s (1/T/((J:ℝ)+1)) r B 1 hv ha
  have : NeZero Y.N := inferInstanceAs (NeZero N)
  exact grid (X := Y) (W := W) hc g hv hp hc'
    (by rw [rate,if_pos (show Y.r₀ = -1 from rfl)];exact ht) hw hα hα' hT hj rfl
    (by change (-1:ℝ) ≤ r;linarith [ha.guard]) hf hs

end Bulk.Turn
