module

public import Bulk.JunctionBoth
public import Bulk.TurnPair

/-! # Macroscopic permutation cycles on the thermal density scale -/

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
open BoseGas2D.Gas (orbit)


lemma with_factor (f : ℝ → ℝ) (hf : ∀ d : ℝ, 0 < d → d ≤ 1 → 0 < f d ∧ f d ≤ 1)
    {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 →
    (n:ℝ)+1 ≤ 2*d*L^3 →
    let x := η*f d
    x^2/2 ≤ pairProbability v L T n ∧
    x ≤ tagMean v L T n (fun i => if x*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    x ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, x*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by
  obtain ⟨θ,d₀,η,hθ,hd₀,hη,h⟩ := thermal hv hi
  refine ⟨θ,min d₀ 1,η,hθ,by positivity,hη,?_⟩
  intro d T hd hd' hT hT'
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hf₀,hf₁⟩ := hf d hd hd₂
  obtain ⟨L₁,h₁⟩ := eventually_atTop.1 (h d T hd hd₁ hT hT')
  let x := η*f d
  have hx : 0 < x := by unfold x; positivity
  refine ⟨max L₁ (max 1 (max (4/d) (4/(x*d)))),by positivity,?_⟩
  intro L n hL hn hn'
  obtain ⟨h₁',h₂⟩ := max_le_iff.mp hL
  obtain ⟨hl,h₃⟩ := max_le_iff.mp h₂
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₃
  have hL' : 0 < L := zero_lt_one.trans_le hl
  have htag : TailAt v L T n x := TailAt.weaken (h₁ L h₁' n hn hn') hv hL' hT
    (mul_le_of_le_one_right hη.le hf₁)
  have hlarge : L ≤ L^3 := le_self_pow₀ hl (by decide)
  rw [div_le_iff₀ hd] at h₄
  rw [div_le_iff₀ (by positivity : 0 < x*d)] at h₅
  have hsmall : 4 ≤ d*L^3 := by nlinarith
  have hpos : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have hbig : 2 ≤ x*(n+1) := by
    have he : L*d ≤ 2*((n:ℝ)+1) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left he hx.le]
  exact ⟨Turn.pair_from_tag hv hL' hT hx hpos hbig htag,htag,
    Turn.event_from_tag hv hL' hT htag⟩

theorem cycles {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 →
    (n:ℝ)+1 ≤ 2*d*L^3 →
    let x := η*√d
    x^2/2 ≤ pairProbability v L T n ∧
    x ≤ tagMean v L T n (fun i => if x*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    x ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, x*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) :=
  with_factor Real.sqrt (fun _ hd hd' =>
    ⟨Real.sqrt_pos.mpr hd,by simpa using Real.sqrt_le_sqrt hd'⟩) hv hi

theorem uniform_cycles {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ d₀ η : ℝ, 0 < θ ∧ 0 < d₀ ∧ 0 < η ∧ ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ θ*d → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → d*L^3/2 ≤ (n:ℝ)+1 →
    (n:ℝ)+1 ≤ 2*d*L^3 →
    η^2/2 ≤ pairProbability v L T n ∧
    η ≤ tagMean v L T n (fun i => if η*(n+1) ≤ (i:ℝ) then 1 else 0) ∧
    η ≤ boseMean v L T (n+1) (fun π _ => if ∃ i, η*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by
  simpa only [mul_one] using with_factor (fun _ => 1) (fun _ _ _ => ⟨one_pos,le_rfl⟩) hv hi

end Bulk.Junction
