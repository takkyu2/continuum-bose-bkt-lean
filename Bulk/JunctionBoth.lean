module

public import Bulk.JunctionBound
public import Bulk.BatchPhysical

/-! # Extending the thermal estimate down to all positive temperatures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Junction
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
variable {θ ζ y J W₀ : ℝ}


def TailAt (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x : ℝ) :=
  x ≤ tagMean v L T n (fun i => if x*(n+1) ≤ (i:ℝ) then 1 else 0)

lemma TailAt.weaken (he : TailAt v L T n y) (hv : IsRepulsive v)
    (hL : 0 < L) (hT : 0 < T) (hl : u ≤ y) : TailAt v L T n u := by
  unfold TailAt tagMean at he ⊢
  refine hl.trans (he.trans (Tag.mono hv hL hT fun π => ?_))
  dsimp only
  split
  · rename_i ht
    rw [ite_eq_left ((mul_le_mul_of_nonneg_right hl (by positivity)).trans ht)]
  split <;> norm_num

lemma thermal (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ,
      0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
      ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
        TailAt v L T n η := by
  obtain ⟨B,θ,η,d₁,hB,hθ,hη,h₁,h⟩ := bound hv hi
  have hb : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨d₂,a,w,u,h₂,_,_,hu,hcold⟩ := Gap.fixed_uniform hv hi (show 0 < 2*B by positivity)
  refine ⟨θ,min (d₁/2) d₂,min η u,hθ,by positivity,by positivity,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨hd₁,hd₃⟩ := le_min_iff.mp hd'
  rcases le_total T (2*B*d) with h₀|h₀
  · obtain ⟨L₀,hL₀,he⟩ := hcold d T hd hd₃ hT h₀
    filter_upwards [eventually_ge_atTop L₀] with L hL n hn hn'
    obtain ⟨_,_,_,_,_,_,hg,_⟩ := (he L n hL hn hn').1
    exact TailAt.weaken hg hv (hL₀.trans_le hL) hT (min_le_right ..)
  have h₃ := h d T hd (by linarith) (by nlinarith) ht
  have h₄ := h (2*d) T (by positivity) (by linarith) (by linarith) (by nlinarith)
  unfold Earn at h₃ h₄
  filter_upwards [h₃,h₄,eventually_gt_atTop (0:ℝ)] with L he he' hL n hn hn'
  rcases le_total ((n:ℝ)+1) (d*L^3) with hm|hm
  · exact TailAt.weaken (he n hn hm) hv hL hT (min_le_left ..)
  exact TailAt.weaken (he' n (by linarith) hn') hv hL hT (min_le_left ..)

end Bulk.Junction
