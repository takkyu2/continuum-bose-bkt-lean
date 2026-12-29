module

public import Bulk.PackingArms
public import Bulk.PackingSpacing
public import Bulk.PackingPlan

/-! # Uniform integrated expansion in the concentrated-core regime -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

open Activity
variable {κ q A C M δ H Q d ξ Y R ε τ : ℝ}

/-- All geometric data are fixed before the side length is sent to infinity. -/
def Ready (B H R δ q α ρ ζ : ℝ) : Prop :=
  ∀ {v : Space → ℝ≥0∞} {N n m j k : ℕ} {s h ε η : ℝ}, IsRepulsive v →
    strength v ≤ 16/ρ → (∀ x, R/ρ < ‖x‖ → v x = 0) →
    (∀ x, v x ≤ ENNReal.ofReal (H*ρ^2)) → (k:ℝ) ≤ α*ρ →
    1 ≤ s → (j+1:ℝ)*h ≤ δ → ArmScale false v N s h ζ B ε η m j →
    ∀ G : Finset (Fin n), ∃ U, Survive.IsExpansion v (N*s) h m s ζ k q (j:=j) G U

theorem uniform (hB : 1 ≤ B) (hH : 0 < H) (hκ : 0 < κ)
    (hR : 0 < R) (hY : 0 < Y) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ α b : ℝ, 0 < α ∧ 0 < b ∧ ∀ ρ : ℝ, 0 < ρ → 1/ρ < b →
      ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ ρ*ζ^3=κ ∧ R/ρ ≤ ζ/2 ∧ Y ≤ ρ*ζ^2 ∧
        Ready B H R δ q α ρ ζ := by
  obtain ⟨d,r,ξ,ε,p⟩ := plan B hH (coefficient_pos B) hκ hδ
    (by positivity : 0 < min q 1 / 3) (by linarith [min_le_right q 1])
  obtain ⟨b,hb,hh⟩ := spacing hκ hR p.small hY
  refine ⟨ξ,min b ξ,p.mark,lt_min hb p.mark,fun ρ hρ ht => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht
  obtain ⟨ζ,hz,hz1,hzε,he,hr,hy⟩ := hh ρ hρ h1
  have hw := p.criteria hρ hz hzε he
  have hξ : 1 ≤ ξ*ρ := ((div_lt_iff₀ hρ).mp h2).le
  refine ⟨ζ,hz,hz1,he,by linarith,hy,?_⟩
  intro v N n m j k s h ε' η hv hc hR' hv' hk hs hd hA G
  have hN : (100:ℝ) ≤ N := by exact_mod_cast hA.cells
  have g := guard hv (by nlinarith : 2 < N*s) hz hz1
    (fun x hx => hR' x (hr.trans_lt hx)) (by positivity) hv'
  exact expand g (scales hρ p.dist p.radius p.rle hξ hc B) hw hk hq hB hd rfl hA G

end Bulk.Packing
