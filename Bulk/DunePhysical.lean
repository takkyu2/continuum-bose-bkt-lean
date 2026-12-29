module

public import Bulk.DuneBound

/-! # Negative local Laplace bound for the exact canonical gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b d₀ θ δ u B : ℝ, 1 ≤ b ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < δ ∧ 0 < u ∧ 0 < B ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → b*d ≤ T → (√T)^3 ≤ θ*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n m : ℕ) (O : Fin m → Space) (f : Space → ℝ), L₀ ≤ L →
    d*L^3/2 ≤ n → (n:ℝ) ≤ 2*d*L^3 → Measurable f → (∀ j, Metric.ball (O j) (B/√d) ⊆ cell L) →
    (∀ p, (∑ j, if torusNorm L (p-O j) < B/√d then (1:ℝ) else 0) ≤ f p) → (∀ p, f p ≤ 1) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      ENNReal.ofReal (Real.exp (-(δ*d/T)*∑ i, f (X i))) *
      ∑ π : Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (w i)))) ≤
      ENNReal.ofReal (Real.exp (-(δ*d/T*(m*u/√d)))) * ENNReal.ofReal (partitionFunction v L T n 0).re := by
  obtain ⟨b,d₀,θ,δ,u,B,hb,hd₀,hθ,hδ,hu,hB,h⟩ := bound hv hi
  refine ⟨b,d₀,θ,δ,u,B,hb,hd₀,hθ,hδ,hu,hB,?_⟩
  intro d T hd hd' ht hc
  have hT := (hd.trans_le (le_mul_of_one_le_left hd.le hb)).trans_le ht
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (h d T hd hd' ht hc)
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n m O f hL hn hn' _ hO hf hf'
  have hl := zero_lt_one.trans_le (max_le_iff.mp hL).1
  have hh (p : Space) : wells L (B/√d) O p ≤ f p := by
    simpa [wells,disk,Shoal.Inside,apply_ite ENNReal.toReal] using hf p
  have he := h₀ L (max_le_iff.mp hL).2 n hn hn' m O f hO hh hf'
  have hq : Current.laplace v L T (-(δ*d/T)) f n ≤
      fac (-(δ*d/T*(m*u/√d))) * Surf.Z v L T n := by
    rw [fac_shift,neg_neg,show δ*d/T = δ*(d*(1/T)) by ring,
      show m*u/√d = m*(u*(1/√d)) by ring]
    exact he
  rw [Unfold.restrict_cell_pi]
  unfold Current.laplace mean at hq
  simp_rw [← heat_bose hv hl (one_div_pos.mpr hT),heat_sum] at hq
  exact hq

end Bulk.Dune
