module

public import Bulk.RoadAbsorb
public import Bulk.RoadThermal

/-! # Arbitrarily strong joint shortage bounds at the thermal scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


set_option maxHeartbeats 600000 in
theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B θ ζ δ A X₀ : ℝ, 1 ≤ B ∧ 0 < θ ∧ 0 < ζ ∧ 0 < δ ∧ δ ≤ 1 ∧ 4 ≤ A ∧ 2*A ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ H : ℝ, 0 < H ∧
    ∀ M P : ℝ, 0 < P → ∃ J D d₀ : ℝ, 0 < J ∧ 1 ≤ D ∧ 0 < d₀ ∧
    ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → (k+1:ℕ)*(1/T)*d ≤ δ →
    J*√d ≤ 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b r : ℝ),
      d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 = ζ →
      5*r+3*(A/√d) ≤ 2*(X/√d) → Cane.Separated L (X/√d) O →
      (∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) →
      ∀ᶠ j in atTop, sample hv hL T n j
        (bill L (tick T j) (A/√d) r (1/√d) H b D M (J*√d) O (k+1)) ≤
        fac (-(m*P))*sample hv hL T n j (fun _ _ => 1) := by
  obtain ⟨B,d₀,θ,ζ,δ,A,x,c,X₀,hB,h₀,hθ,hζ,hδ,hA,hx,hc,hX₀,h⟩ := Gate.bound hv hi
  have ha : 0 < A := by linarith
  refine ⟨B,θ,ζ,min δ 1,A,X₀,hB,hθ,hζ,by positivity,min_le_right ..,hA,hX₀,?_⟩
  intro X hX
  obtain ⟨H,u,hH,hu,he⟩ := h X hX
  refine ⟨H,hH,?_⟩
  intro M P hP
  let y := max M (4+(P+10))
  have hy : 4+(P+10) ≤ y := le_max_right ..
  obtain ⟨J,D,d₁,c',hJ,hD,h₁,hprice⟩ :=
    choose hx (show 0 < y by linarith) hu ha hζ (le_max_left ..)
  obtain ⟨d₂,h₂,hdil⟩ := dilute hθ hJ hc (show 0 < P+10 by positivity)
  refine ⟨J,D,min d₀ (min d₁ d₂),hJ,hD,by positivity,?_⟩
  intro d T k hd hd' hT ht hk
  obtain ⟨hd₀,hdd⟩ := le_min_iff.mp hd'
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hdd
  obtain ⟨hk₀,hk₁⟩ := le_min_iff.mp hk
  have ht₀ := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) hd) hT
  obtain ⟨hj,hk',hh⟩ := hdil hd hd₂ ht₀ ht hk₁
  refine ⟨hj,?_⟩
  filter_upwards [he d T k hd hd₀ hT ht hk₀,eventually_ge_atTop (1/√d)] with L hl hl'
  intro hL n m O b r hn hn' hm hb hb' hb₃ hr ho ho'
  have ha₀ : 1/√d ≤ A/√d := by gcongr;linarith
  have hX' : 2*(A/√d) ≤ X/√d := by
    rw [← mul_div_assoc];exact div_le_div_of_nonneg_right (hX₀.trans hX) (by positivity)
  have ha' : 0 < X/√d := lt_of_lt_of_le (by positivity) hX'
  have hg : 3*(A/√d)+b ≤ 2*(X/√d) := by linarith
  have hr' : 3*r ≤ 2*(X/√d) := by linarith
  filter_upwards [hl hL ht₀ n m O b r hn hn' hm hb hb' hb₃ hr' ho ho',
    lower hv hL ht₀ n] with j hq hu'
  have hp := average hv hL T ho ha' hm hb (hb'.trans ha₀) (hb'.trans hl') hr hg ha₀
    (by positivity) hj hk' (hprice hd hd₁ hb hb₃ m) hy n j (tick T j) H
  rw [show 2*(x/2*(m/√d)) = x*(m/√d) by ring] at hp
  exact absorb hm (hh m) hp hq hu'

end Bulk.Road
