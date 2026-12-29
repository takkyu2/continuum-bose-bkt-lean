module

public import Bulk.BundlesCount
public import Bulk.GapPhysical

/-! # A density-independent lower bound on the stiffness fraction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bundles
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
open Dial Gauge
variable {P₀ : ℝ} {J₀ : Walk.Risk n j} {W₁ : Finset (Vertex g)}


open Track
variable {γ ξ τ₀ κ μ J₀' : ℝ} {g₀ : ℕ} {d₀ : ℝ}
open Cord

theorem thermal (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ a : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < a ∧ ∀ d T : ℝ,
      0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
      ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
        twistBounds v d L T n a := by
  obtain ⟨B,θ,d₁,A,hB,hθ,h₁,hA,h⟩ := warm hv hi
  have hb := zero_lt_one.trans_le hB
  obtain ⟨d₂,a,w,u,h₂,ha,_,_,hcold⟩ := Gap.fixed_uniform hv hi (show 0 < 2*B by positivity)
  refine ⟨θ,min (d₁/2) d₂,min A a,hθ,by positivity,by positivity,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  rcases le_total T (2*B*d) with h₀|h₀
  · obtain ⟨L₀,hL₀,he⟩ := hcold d T hd hd₂ hT h₀
    filter_upwards [eventually_ge_atTop L₀] with L hL n hn hn'
    have hh : Strong v d L T a n := fun z => ((he L n hL hn hn').2 z).2
    have hL' := hL₀.trans_le hL
    exact (hh.tighten hL' (mul_le_mul_of_nonneg_right (min_le_right A a) hd.le)).twist
      hv hL' hT (by positivity) hn'
  have h₃ := h d T hd (by linarith) (by nlinarith) ht
  have h₄ := h (2*d) T (by positivity) (by linarith) (by linarith) (by nlinarith)
  unfold Earn at h₃ h₄
  filter_upwards [h₃,h₄,eventually_gt_atTop (0:ℝ)] with L he he' hL n hn hn'
  apply Strong.twist _ hv hL hT (by positivity) hn'
  have hm := mul_le_mul_of_nonneg_right (min_le_left A a) hd.le
  rcases le_total ((n:ℝ)+1) (d*L^3) with hn₀|hn₀
  · exact (he n hn hn₀).tighten hL hm
  exact (he' n (by linarith) hn').tighten hL (hm.trans (by nlinarith))

end Bulk.Bundles
