module

public import Bulk.CordFloor

/-! # The all-angle stiffness bound across both temperature ranges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cord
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
open BoseGas2D.Gas.Phase (loss rate)
variable {γ : ℝ} {i₀ : Fin 3}
open Track
variable {g₀ : ℕ} {d₀ : ℝ}


lemma cold (hb : 0 < B) (ha : 0 < A) (hc : 0 < C) (hd : 0 < d)
    (hd' : d ≤ (A/(2*C*B))^2) (ht : T ≤ 2*B*d) :
    C*T/√d ≤ A := by
  have he : √d ≤ A/(2*C*B) := (Real.sqrt_le_iff.mpr ⟨by positivity,hd'⟩)
  rw [le_div_iff₀ (by positivity)] at he
  rw [div_le_iff₀ (by positivity)]
  have h₀ := Real.sq_sqrt hd.le
  nlinarith only [mul_le_mul_of_nonneg_left ht hc.le,
    mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg d),
    congrArg (fun x => 2*C*B*x) h₀]

theorem thermal (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ C : ℝ, 0 < C → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d T : ℝ,
      0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
      ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, d*L^3/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ 2*d*L^3 →
        twistBounds v d L T n (C*T/√d) := by
  obtain ⟨B,θ,A,hB,hθ,hA,hh⟩ := Cord.bound hv hi
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ha : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨d₂,a,w,u,h₂,ha',_,_,hcold⟩ := Gap.fixed_uniform hv hi (show 0 < 2*B by positivity)
  refine ⟨θ,hθ,?_⟩
  intro C hc
  obtain ⟨f,hf⟩ := exists_nat_gt (max 1 (C*(11520*A*Real.pi^2)))
  obtain ⟨hf₀,hf₁⟩ := max_lt_iff.mp hf
  obtain ⟨d₁,h₁,h⟩ := hh f (by exact_mod_cast hf₀.le)
  refine ⟨min (min (d₁/2) d₂) ((a/(2*C*B))^2),by positivity,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨hl,hd₅⟩ := le_min_iff.mp hd'
  obtain ⟨hd₁,hd₃⟩ := le_min_iff.mp hl
  rcases le_total T (2*B*d) with h₀|h₀
  · obtain ⟨L₀,hL₀,he⟩ := hcold d T hd hd₃ hT h₀
    filter_upwards [eventually_ge_atTop L₀] with L hL n hn hn'
    have hh' : Strong v d L T a n := fun z => ((he L n hL hn hn').2 z).2
    have hL' := hL₀.trans_le hL
    exact (hh'.tighten hL' (mul_le_mul_of_nonneg_right (cold hb ha' hc hd hd₅ h₀) hd.le)).twist
      hv hL' hT (by positivity) hn'
  have h₃ := h d T hd (by linarith) (by nlinarith) ht
  have h₄ := h (2*d) T (by positivity) (by linarith) (by linarith) (by nlinarith)
  unfold Earn at h₃ h₄
  filter_upwards [h₃,h₄,eventually_gt_atTop (0:ℝ)] with L he he' hL n hn hn'
  apply Strong.twist _ hv hL hT (by positivity) hn'
  rcases le_total ((n:ℝ)+1) (d*L^3) with hm|hm
  · exact (he n hn hm).tighten hL (coeff hT hd le_rfl ha hf₁.le)
  exact (he' n (by linarith) hn').tighten hL (coeff hT hd (by linarith) ha hf₁.le)

end Bulk.Cord
