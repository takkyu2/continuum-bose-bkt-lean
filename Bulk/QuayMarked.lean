module

public import Bulk.QuayCap

/-! # Uniform local large-deviation bound after marking strings on the grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}

lemma window (hA : 0 < A) (hs : 0 < s) (hH : 0 < H) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ Canal.rate D * Mast.cost ≤ Real.exp (-H) ∧
    ∀ d t : ℝ, 0 < d → 0 < t → t*d ≤ δ →
      16*(2*t) ≤ (A/√d)^2 ∧ D * √t ≤ s/√d := by
  have := Mast.cost_pos
  let D := √(144*(4+H+Mast.cost))
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D,min 1 (min (A^2/32) (s^2/D^2)),hD.le,by positivity,min_le_left _ _,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (show Mast.cost ≤ Real.exp Mast.cost by
      linarith [Real.add_one_le_exp Mast.cost]) (show 0 ≤ Canal.rate D from (Real.exp_pos _).le)).trans ?_
    rw [Canal.rate,← Real.exp_add,Real.exp_le_exp]
    unfold D
    rw [Real.sq_sqrt (by positivity)]
    linarith
  intro d t hd ht he
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp he).2
  constructor
  · rw [div_pow,Real.sq_sqrt hd.le,le_div_iff₀ hd]
    linarith
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,div_pow,Real.sq_sqrt ht.le,
    Real.sq_sqrt hd.le,le_div_iff₀ hd]
  linarith [(le_div_iff₀ (by positivity)).mp h₂]

theorem marked (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b H : ℝ, 1 ≤ b ∧ 0 < H ∧ ∀ A s ε : ℝ, H ≤ A → 0 < s → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d → ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (_ : 0 < T) (n m k r : ℕ)
        (O : Fin m → Space) (α : ℝ), (n:ℝ) ≤ d*L^3 → Separated L (A/√d) O →
      (k+1:ℕ)*(1/T)*d ≤ δ → 0 ≤ α → α ≤ 1 → α ≤ 2*(d*strength v/T) →
      ε*(α*m/√d) ≤ r → ∀ᶠ j in atTop,
        sample hv hL T n j (Harbor.fee L (A/√d) (s/√d) α O k r) ≤
          5*(fac (-(α*m/√d))*Surf.Z v L T n) := by
  obtain ⟨b,H,C,hb,hH,hC,h⟩ := Marsh.outer hv hi
  refine ⟨b,H,hb,hH,?_⟩
  intro A s ε ha hs hε
  have hA := hH.trans_le ha
  obtain ⟨D,δ,hD,hδ,hδ',hfee,hw⟩ := window hA hs
    (show 0 < 3*strength v+(C*A^3+1)/ε by positivity)
  refine ⟨δ,hδ,hδ',?_⟩
  intro d T hd hd' ht hcr
  have ht' := (hd.trans_le (le_mul_of_one_le_left hd.le hb)).trans_le ht
  filter_upwards [h d T hd hd' ht hcr,Shore.activity hv hi hd ht'] with L hh hz
  intro hL hT n m k r O α hn hO hk' hα hα' hα'' he
  have hr : H ≤ A/√d * √d := by rw [div_mul_cancel₀ _ (by positivity : √d ≠ 0)];exact ha
  have hp := fun j hj => hh j m _ O ((Nat.cast_le.mpr (show j ≤ n from hj)).trans hn) hr hO
  obtain ⟨h₁,h₂⟩ := hw d ((k+1:ℕ)*(1/T)) hd (by positivity) hk'
  filter_upwards [grid_cap hv hL hT (by positivity) hO h₁ hfee hD h₂ hα hα' hα'' hp
    (fun i hi' => hz _ ((Nat.cast_le.mpr hi').trans hn)) r] with j hj
  exact hj.trans (mul_le_mul_right (mul_le_mul_left
    (fac_le.mpr (Mast.rate hd hi hA hC hε (hk'.trans hδ') he)) _) _)

end Bulk.Quay
