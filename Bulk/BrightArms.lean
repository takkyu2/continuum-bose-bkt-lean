module

public import Bulk.BrightGrid
public import Bulk.TurnSeparate
public import Bulk.GapScale

/-! # Specialization to a genuine pair of short physical arms -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bright
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}


def portion (B : ℝ) := min (lowerConst B/8) 1 / 8

lemma portion_pos (hB : 1 ≤ B) : 0 < portion B := by
  have := lowerConst_pos hB
  unfold portion
  positivity

lemma portion_le (B : ℝ) : portion B ≤ 1 := by
  unfold portion
  linarith [min_le_right (lowerConst B / 8) (1:ℝ)]

lemma separation (K : ℕ) (hB : 1 ≤ B) (hd : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ ζ, 0 < ζ → ζ ≤ 1 → ζ ≤ ε →
    (K:ℝ) * loss B ζ ≤ δ * (32 * portion B) := by
  have hB0 : 0 < B := by linarith
  let a := (K:ℝ)*(4*Real.pi*(1/B))^(-(3/2:ℝ))*64
  have ha : 0 ≤ a := by unfold a;positivity
  have hl := portion_pos hB
  refine ⟨δ * (32 * portion B) / (a+1),by positivity,fun ζ hζ h1 he => ?_⟩
  have hp : ζ^3 ≤ ζ := by nlinarith [mul_nonneg hζ.le (sub_nonneg.mpr (pow_le_one₀ hζ.le h1 (n:=2)))]
  rw [le_div_iff₀ (by positivity)] at he
  rw [show (K:ℝ) * loss B ζ = a * ζ^3 by unfold a loss;ring]
  linarith [mul_le_mul_of_nonneg_left hp ha]

variable {Y : Picks} [NeZero k] [NeZero n] {ζ : ℝ}

set_option maxHeartbeats 480000 in
theorem Tuned.arms (h : Tuned Y b (portion B) δ c C) (hB : 1 ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hD : 0 < D) (hc : 4*c ≤ δ)
    (hθ : 0 ≤ θ) (ht : θ ≤ tolerance D δ) (ht' : θ ≤ Y.p/4)
    (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hn : ρ*(k*s)^3/2 ≤ n) (hk : b^l = k) (hs : 1 ≤ s) (hz : ζ ≤ 1)
    (hcharge : Y.K * loss B ζ ≤ δ*(32*portion B)) (hμ : Y.a ≤ ρ*s^3)
    (ha : ArmScale false v k s (1/T/((J:ℝ)+1)) ζ B ε η m j)
    (hex : ∀ G : Finset (Fin n),
      ∃ U, IsExpansion v (k*s) (1/T/((J:ℝ)+1)) m s ζ Y.K (Y.p/16) (j:=j) G U)
    (h2 : Second v (k*s) T ρ D m n k J)
    (hf :
      let X := model v k s (1/T/((J:ℝ)+1)) ζ B (Y.a/(ρ*s^3)) m Y.K Y.M
      letI : NeZero X.N := inferInstanceAs (NeZero k)
      Fair X ρ T c C θ n hj) :
    Tag.z v (k*s) T m J (n:=n) (fun _ => target δ n) ≤ Tag.z v (k*s) T m J (n:=n) same := by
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
  exact h.grid (X:=X) (W:=W) hr (portion_le B) hd hd' hD hc hθ ht ht' hv hρ hT hj rfl
    hn g room hcharge hk rfl rfl rfl rfl hμ hw h2 hf

end Bulk.Bright
