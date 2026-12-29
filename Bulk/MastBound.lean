module

public import Bulk.MastFinite
public import Bulk.MastRate

/-! # Exponential tail for large displacements among selected segments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b H : ℝ, 1 ≤ b ∧ 0 < H ∧ ∀ A s ε : ℝ, H ≤ A → 0 < s → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d → ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m k r : ℕ)
        (O : Fin m → Space) (α : ℝ), (n:ℝ) ≤ d*L^3 → Separated L (A/√d) O →
      0 < k → k*(1/T)*d ≤ δ → 0 ≤ α → α ≤ 1 → α ≤ 2*(d*strength v/T) →
      ε*(α*m/√d) ≤ r →
        Tide.trace hv hL hT (Keel.tail (n:=n) α k r (Far L (A/√d) (s/√d) O)) ≤
          4*(fac (-(α*m/√d))*Surf.Z v L T n) := by
  obtain ⟨b,H,C,hb,hH,hC,h⟩ := Marsh.outer hv hi
  refine ⟨b,H,hb,hH,?_⟩
  intro A s ε ha hs hε
  have hA := hH.trans_le ha
  obtain ⟨δ,hδ,hδ',hw⟩ := window hA hs
    (show 0 < 3*strength v+(C*A^3+1)/ε by positivity)
  refine ⟨δ,hδ,hδ',?_⟩
  intro d T hd hd' ht hcr
  have ht' := (hd.trans_le (le_mul_of_one_le_left hd.le hb)).trans_le ht
  filter_upwards [h d T hd hd' ht hcr,Shore.activity hv hi hd ht'] with L hh hz
  intro hL hT n m k r O α hn hO hk hk' hα hα' hα'' he
  have hr : H ≤ A/√d * √d := by rw [div_mul_cancel₀ _ (by positivity : √d ≠ 0)];exact ha
  have hp := fun j hj => hh j m _ O ((Nat.cast_le.mpr (show j ≤ n from hj)).trans hn) hr hO
  obtain ⟨h₁,h₂⟩ := hw d (k*(1/T)) hd (by positivity) hk'
  refine le_trans (finite hv hL hT (by positivity) (by positivity) hO hk h₁ h₂ hα hα' hα'' hp
    (fun i hi' => hz _ ((Nat.cast_le.mpr hi').trans hn)) r) ?_
  exact mul_le_mul_right (mul_le_mul_left
    (fac_le.mpr (rate hd hi hA hC hε (hk'.trans hδ') he)) _) _

end Bulk.Mast
