module

public import Bulk.CurrentBound

/-! # The position observable in the canonical ensemble, including all lifts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
variable {f : Space → ℝ} {ν : Measure Space} [IsFiniteMeasure ν] {x α β γ r₀ : ℝ}

theorem physical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {c : ℝ} (hc : 0 < c) :
    ∃ b A R : ℝ, 1 ≤ b ∧ 0 < A ∧ 0 < R ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
    critical*(√T)^3 ≤ d → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ) (s : ℝ), L₀ ≤ L →
    (n:ℝ) ≤ d*L^3 → A ≤ s*√d → ∀ (ν : Measure Space) [IsFiniteMeasure ν] (f : Space → ℝ),
    Measurable f → (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
    (∀ p, ENNReal.ofReal (f p) ≤ ∫⁻ z, if torusNorm L (p-z) < s then (1 : ℝ≥0∞) else 0 ∂ν) →
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ X in {X : Fin n → Space | ∀ i, X i ∈ cell L},
      ENNReal.ofReal (Real.exp (c*d/T*∑ i, f (X i))) *
      ∑ π : Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ, ENNReal.ofReal
        (planeKernel v L (1/T) X (fun i => X (π i) + period L (u i)))) ≤
      ENNReal.ofReal (Real.exp (c*d/T*(R*d*s^3*(ν Set.univ).toReal))) *
        ENNReal.ofReal (partitionFunction v L T n 0).re := by
  obtain ⟨b,A,R,hb,hA,hR,h⟩ := bound hv hi hc
  refine ⟨b,A,R,hb,hA,hR,?_⟩
  intro d T hd hb' hT' hcrit
  have ht := (hd.trans_le (le_mul_of_one_le_left hd.le hb)).trans_le hT'
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (h d T hd hb' hT' hcrit)
  refine ⟨max 1 L₀,le_max_left _ _,?_⟩
  intro L n s hL hn hs ν _ f hf hf₀ hf₁ hν
  have hL' := zero_lt_one.trans_le (max_le_iff.mp hL).1
  have he := h₀ L (max_le_iff.mp hL).2 n s hn hs ν f hf hf₀ hf₁ hν
  rw [Unfold.restrict_cell_pi]
  unfold laplace mean at he
  simp_rw [← heat_bose hv hL' (one_div_pos.mpr ht),heat_sum] at he
  exact he

end Bulk.Current
