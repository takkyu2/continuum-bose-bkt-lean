module

public import Bulk.CurrentLaplace
public import Bulk.CurrentConstants

/-! # An exponential moment uniform over finite mixtures of balls -/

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

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) (hc : 0 < c) :
    ∃ b A R : ℝ, 1 ≤ b ∧ 0 < A ∧ 0 < R ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d →
      ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (s : ℝ), (n:ℝ) ≤ d*L^3 → A ≤ s*√d →
        ∀ (ν : Measure Space) [IsFiniteMeasure ν] (f : Space → ℝ), Measurable f →
        (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
        (∀ p, ENNReal.ofReal (f p) ≤ ∫⁻ z, disk L s z p ∂ν) →
        laplace v L T (c*d/T) f n ≤
          ENNReal.ofReal (Real.exp (c*d/T*(R*d*s^3*(ν Set.univ).toReal)))*Surf.Z v L T n := by
  obtain ⟨b,A,R,hb,hA,hR,h⟩ := select_plan hv hi (show 0 < 3*strength v+c by positivity)
  refine ⟨b,A,2*R,hb,hA,by positivity,?_⟩
  intro d T hd hb' hT' hcrit
  have ht := (hd.trans_le (le_mul_of_one_le_left hd.le hb)).trans_le hT'
  filter_upwards [h d T hd hb' hT' hcrit, Shore.activity hv hi hd ht] with L h₁ h₂
  obtain ⟨hL,hT,h₁⟩ := h₁
  intro n s hn hs ν _ f hf h₀ h₁' hν
  have hp : 0 < s := pos_of_mul_pos_left (hA.trans_le hs) (Real.sqrt_nonneg _)
  obtain ⟨ε,k,u,H,hh⟩ := h₁ s hs
  rw [show (3*strength v+c)*(d*(1/T)) = 3*(d*strength v/T)+c*d/T by ring] at hh
  have hv' := mgf (n:=n) (hT:=hT) hh (by positivity) (by positivity) (by positivity) hf h₀ h₁' hν
    (fun j hj => h₂ j (le_trans (by exact_mod_cast Nat.succ_le_of_lt hj) hn))
  convert hv' using 4
  ring

end Bulk.Current
