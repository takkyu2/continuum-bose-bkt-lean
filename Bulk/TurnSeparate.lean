module

public import Bulk.TurnArms
public import Bulk.SurviveIntegral

/-! # Exchange estimate without relaxing the guard on the middle points -/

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

theorem narrow_grid (hc : Calibrated b m) (hv : IsRepulsive v)
    (hp : 0 < p) (hc' : (b:ℝ)^6 * (2*p) ≤ 1/8)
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
    (hs : s ≤ D) :
    Tag.z v (N*s) T l J (n := n) (fun _ => base b m D (N*s)) ≤
      Tag.z v (N*s) T l J (n := n) longest := by
  let Y : Par := ⟨v,N,s,1/T/((J:ℝ)+1),r,1/4,lowerConst B,α,l,K,M⟩
  have hN : 20 < (N:ℝ) := by exact_mod_cast (show 20 < N by have := ha.cells;omega)
  have hwide : 20*s < Y.L := mul_lt_mul_of_pos_right hN ha.side
  have g : Good Y B j :=
    ⟨⟨hB,ha.side,ha.step,ha.time_lower,ha.time_upper,rfl⟩,
      .inr ⟨hs₀,hwide,ha.guard,hr,hc₀⟩,rfl⟩
  choose W hw using hex
  have : NeZero Y.N := inferInstanceAs (NeZero N)
  exact grid (X := Y) (W := W) hc g hv hp hc'
    (by rw [rate,if_neg (show Y.r₀ ≠ -1 by change r ≠ -1;linarith [ha.guard])];exact ht)
    hw hα hα' hT hj rfl le_rfl hf hs

lemma room_size (K : ℕ) {B : ℝ} (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧ ∀ ζ, 0 < ζ → ζ ≤ 1 → ζ ≤ ε →
    (K:ℝ) * loss B ζ ≤ 2 * (min (lowerConst B / 8) 1 / 8) := by
  have hB0 : 0 < B := by linarith
  let v := (K:ℝ)*(4*Real.pi*(1/B))^(-(3/2:ℝ))*64
  have hv : 0 ≤ v := by unfold v;positivity
  have hl := lowerConst_pos hB
  refine ⟨2 * (min (lowerConst B / 8) 1 / 8) / (v+1),by positivity,
    fun ζ hζ h1 he => ?_⟩
  have hp : ζ^3 ≤ ζ := by nlinarith [mul_nonneg hζ.le (sub_nonneg.mpr (pow_le_one₀ hζ.le h1 (n:=2)))]
  rw [le_div_iff₀ (by positivity)] at he
  rw [show (K:ℝ) * loss B ζ = v * ζ^3 by unfold v loss;ring]
  linarith [mul_le_mul_of_nonneg_left hp hv]

end Bulk.Turn
