module

public import Bulk.AtollWarm
public import Bulk.BundlesThermal
public import Bulk.NearIdealBand

/-! # All temperatures up to a fixed fraction of the ideal value -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory Finset
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}



theorem twist (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ ρ₀ a : ℝ, 0 < ρ₀ ∧ 0 < a ∧ ∀ ρ T : ℝ,
      0 < ρ → ρ ≤ ρ₀ → 0 < T → T ≤ (1-ε)*idealTemperature ρ →
      ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
        |((n+1:ℕ):ℝ)/(ρ*L^3)-1| ≤ deficit ε/8 → twistBounds v ρ L T n a := by
  obtain ⟨θ,d₁,a₁,hθ,h₁,ha₁,hcold⟩ := Bundles.thermal hv hi
  let Δ := deficit ε
  obtain ⟨hΔ,hΔ'⟩ : 0 < Δ ∧ Δ < 1 := deficit_range he he'
  obtain ⟨d₂,a₂,h₂,ha₂,hwarm⟩ := Atoll.warm hv hi (show 0 < Δ/256 by positivity)
    (by linarith) (show 0 < 2/θ by positivity)
  let a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  refine ⟨min d₁ (d₂/2),a,by positivity,ha,?_⟩
  intro ρ T hρ hd hT ht
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd
  rcases le_total ((√T)^3) (θ*ρ) with h|h
  · filter_upwards [hcold ρ T hρ hd₁ hT h,eventually_gt_atTop (0:ℝ)] with L hl hL n hn
    obtain ⟨_,_,hl₀,hu⟩ := window hΔ' hρ hL hn
    rw [Nat.cast_add_one] at hl₀ hu
    have hstrong : Cord.Strong v ρ L T a₁ n := fun z => (hl n hl₀ hu z).2
    exact (hstrong.tighten hL (mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) hρ.le)).twist
      hv hL hT ha hu
  let d := (1+Δ/4)*ρ
  have hd₀ : ρ ≤ d := le_mul_of_one_le_left hρ.le (by linarith)
  have hd' : d ≤ 2*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
  have hc := capacity he' hρ hT ht
  have hl : critical*(√T)^3 ≤ d :=
    hc.trans ((mul_le_of_le_one_left hρ.le (by linarith : 1-deficit ε ≤ 1)).trans hd₀)
  have hu : d ≤ (2/θ)*(√T)^3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
    linarith only [h,mul_le_mul_of_nonneg_right hd' hθ.le]
  let p : Channel.Scale (2/θ) := ⟨d,T,hρ.trans_le hd₀,hT,hl,hu⟩
  have hh : Atoll.Earn v (Δ/256) d T a₂ := hwarm p (hd'.trans (by linarith))
  unfold Atoll.Earn at hh
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with L hl' hL n hn
  obtain ⟨_,_,_,hu'⟩ := window hΔ' hρ hL hn
  rw [Nat.cast_add_one] at hu'
  have hw := hl' n (inside hΔ hΔ' hρ hL hc hn)
  have hf : a*ρ ≤ a₂*d := mul_le_mul (min_le_right _ _) hd₀ hρ.le ha₂.le
  exact (hw.tighten hL hf).twist hv hL hT ha hu'

end Bulk.NearIdeal
