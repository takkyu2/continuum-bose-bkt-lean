module

public import Bulk.PortPrice

/-! # Local strings that stay in a prescribed tube at every time slice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Port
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
open Quay
variable {π : Perm (Fin n)} {R₀ : ℝ}

theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ A x c : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ (d T : ℝ) (k : ℕ), 0 < d →
      d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → (k+1:ℕ)*(1/T)*d ≤ δ →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
        d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 ≤ ζ →
        Separated L (2*(A/√d)) O → (∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) →
        ∀ᶠ j in atTop, sample hv hL T n j (loss L (A/√d) b (s/√d) (x*(m/√d)) O k) ≤
          fac (-(c*Pier.size m d T))*Surf.Z v L T n := by
  obtain ⟨B,D,θ,ζ,A,u,c,hB,hD,hθ,hζ,hA,hu,hc,hL⟩ := Dock.bound hv hi
  obtain ⟨B₁,H,hB₁,hH,hE⟩ := Quay.bound hv hi
  let J := max A H
  let x := min (u/2) 1
  let a := min (c/2) (x*strength v/16)
  have hj : A ≤ J := le_max_left _ _
  have hJ : 0 < J := by linarith
  have hx : 0 < x := by unfold x;positivity
  have ha : 0 < a := by unfold a;positivity
  let B' := max B B₁
  have hB' : 1 ≤ B' := hB.trans (le_max_left _ _)
  have hB₀ : 0 < B' := zero_lt_one.trans_le hB'
  have hz := critical_pos
  let θ' := min θ (min (1/critical) (min 1 ((strength v*(a/3*1/2/strength v))^2)))
  refine ⟨B',min D (1/B'),θ',ζ,J,x,a,hB',by positivity,by unfold θ';positivity,
    hζ,hA.trans hj,hx,ha,?_⟩
  intro s hs hs'
  obtain ⟨δ,hδ,hdock⟩ := hL s hs hs'
  obtain ⟨δ',hδ',_,he⟩ := hE J s x (le_max_right _ _) hs hx (min_le_right _ _)
  refine ⟨min δ δ',by positivity,?_⟩
  intro d T k hd hd' ht ht' hk
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have hd₃ : B'*d ≤ 1 := (mul_comm _ _).le.trans ((le_div_iff₀ hB₀).mp hd₂)
  have hd₄ := (le_mul_of_one_le_left hd.le hB').trans hd₃
  have ht₀ := mul_le_mul_of_nonneg_right (show B ≤ B' from le_max_left _ _) hd.le
  have ht₁ := mul_le_mul_of_nonneg_right (show B₁ ≤ B' from le_max_right _ _) hd.le
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_refl θ')
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  have hcr : critical*(√T)^3 ≤ d := by
    refine (mul_le_mul_of_nonneg_left ht' hz.le).trans ?_
    rw [← mul_assoc,mul_comm critical]
    exact mul_le_of_le_one_left hd.le ((le_div_iff₀ hz).mp h₃)
  filter_upwards [hdock d T (k+1) hd hd₁ (ht₀.trans ht) (ht'.trans (mul_le_mul_of_nonneg_right h₁ hd.le))
    (Nat.succ_pos _) (le_min_iff.mp hk).1,he d T hd (ht₁.trans hd₃) (ht₁.trans ht) hcr]
    with L hl hfar
  intro hl' hT n m O b hn hn' hm hb hb' hb₃ h hO
  have hr := div_le_div_of_nonneg_right hj (Real.sqrt_nonneg d)
  have hlong := hl hl' hT n m O b hn hn' hm hb hb' hb₃ (Dock.shrinks h (by linarith))
    (fun i => Set.Subset.trans (Metric.ball_subset_ball hr) (hO i))
  have hn₀ : 0 ≤ Pier.size m d T := by unfold Pier.size;positivity
  refine estimate hv hl' hT hr ?_ hlong
    (hfar hl' hT n m k O hn' (Dock.shrinks h (by linarith [show 0 < J/√d by positivity]))
      (le_min_iff.mp hk).2)
    (Dock.large hd hT hi hd₄ hm ha ht' h₅ h₆) ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show x ≤ u/2 from min_le_left _ _]) (by positivity)
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (by linarith [show a ≤ c/2 from min_le_left _ _]) hn₀
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [show a ≤ x*strength v/16 from min_le_right _ _]) hn₀

end Bulk.Port
