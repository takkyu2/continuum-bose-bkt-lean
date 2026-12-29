module

public import Bulk.GapIntegral
public import Bulk.Matter

/-! # Separation can be fixed before the volume and the mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set Classical DefectBound
open scoped ENNReal
open Unfold
variable {v : Space → ℝ≥0∞} {L h s t u ζ δ B ρ : ℝ} {m n j : ℕ} {a a' z z' : Space}


variable {η κ ε R K : ℝ}

def needed (K B η : ℝ) := 65536 * Real.exp (9*B) * √(2048*K) / η

lemma choose_distance {D : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hε : 0 < ε) (hR : 0 < R) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → 1/ρ < ρ₁ →
      ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ζ ≤ ε ∧ ρ*ζ^3 ≤ κ ∧ R/ρ ≤ ζ/2 ∧ D ≤ ρ*ζ^2 := by
  let x := min 1 (min ε (min (κ/D) (D/(2*R))))
  have hx : 0 < x := by unfold x; positivity
  refine ⟨x^2/D,by positivity,fun ρ hρ ht => ?_⟩
  let ζ := √(D/ρ)
  have hz : 0 < ζ := by unfold ζ; positivity
  have he : ρ*ζ^2 = D := by unfold ζ; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hzx : ζ ≤ x := by
    rw [div_lt_div_iff₀ hρ hD] at ht
    apply le_of_sq_le_sq _ hx.le
    exact le_of_mul_le_mul_left (by linarith) hρ
  simp only [x,le_min_iff] at hzx
  obtain ⟨h1,h2,h3,h4⟩ := hzx
  refine ⟨ζ,hz,h1,h2,?_,?_,he.ge⟩
  · rw [le_div_iff₀ hD] at h3
    rw [show ρ*ζ^3 = ζ*D by rw [← he]; ring]
    exact h3
  · rw [le_div_iff₀ (by positivity),← he] at h4
    rw [div_le_div_iff₀ hρ (by norm_num)]
    exact le_of_mul_le_mul_left (by nlinarith only [h4]) hz

lemma possible (hK : 0 < K) (hη : 0 < η) (B : ℝ) : 0 < needed K B η := by
  unfold needed; positivity

lemma price (hρ : 0 < ρ) (hv : strength v ≤ 16/ρ) (hz : 0 < ζ)
    (hη : 0 < η) (he : needed K B η ≤ ρ*ζ^2) (hδ : δ ≤ 2048*K) :
    2 * (scale B ζ * (4*√δ) * strength v) ≤ η := by
  have hK : 0 ≤ scale B ζ := by unfold scale; positivity
  have hv' : 0 ≤ strength v := ENNReal.toReal_nonneg
  calc
    _ ≤ 2 * (scale B ζ * (4*√(2048*K)) * (16/ρ)) := by gcongr
    _ ≤ η := by
      unfold scale
      unfold needed at he
      rw [div_le_iff₀ hη] at he
      field_simp
      linarith

variable [ThermalWindow] [Regime]

lemma arms {k : ℕ} (gas : Matter ρ m)
    (hk : 100 ≤ k) (hρ : 0 < ρ) (hη : 0 < η) (hB : 1 ≤ B)
    (hh : 0 < h) (hs : 1 ≤ s) (hK : s^2 ≤ 1024*K)
    (hl : s^2/B ≤ (j+1:ℝ)*h) (hu : (j+1:ℝ)*h ≤ 2*s^2/B)
    (hz : 0 < ζ) (hz1 : ζ ≤ 1) (he : ζ ≤ ε*s)
    (hD : needed K B η ≤ ρ*ζ^2) (hr : ∀ x, ζ/2 < ‖x‖ → gas.core x = 0) :
    ArmScale false gas.core k s h ζ B ε η m j := by
  have hv := gas.rep hρ
  have hs0 := one_pos.trans_le hs
  have hL : 20*s < k*s := by
    have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hd : (j+1:ℝ)*h ≤ 2048*K :=
    hu.trans ((div_le_self (by positivity) hB).trans (by linarith))
  refine ⟨hk,hs0,hh,hz,he,hl,hu,fun x hx => reach hv hr _ x (by linarith),
    fun h => by contradiction,?_⟩
  intro a a' z z' ha ha' hx hy
  have hδ : 0 < (j+1:ℝ)*h := by positivity
  exact (pair hv hL hs0 hh hB hl hz hr m ha ha' hx hy).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (price hρ (gas.total hρ) hz hη hD hd)
      (mul_nonneg (Unfold.heat_nonneg hδ _) (Unfold.heat_nonneg hδ _))))

end Bulk.Gap
