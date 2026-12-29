module

public import Bulk.BundlesBound
public import Bulk.CordFloor

/-! # Rounding the thermal bundle count without losing the stiffness fraction -/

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

lemma count (hθ : 0 < θ) (hκ : 0 < κ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d T : ℝ}, 0 < d → d ≤ d₀ → 0 < T → (√T)^3 ≤ θ*d →
      ∃ f : ℕ, 1 ≤ f ∧ (f:ℝ)*T ≤ κ*√d ∧ κ/2*√d ≤ (f:ℝ)*T := by
  obtain ⟨d₀,h₀,h⟩ := small_cube (show 0 < θ^2 by positivity) (half_pos hκ)
  refine ⟨d₀,h₀,?_⟩
  intro d T hd hd' hT ht
  have hu := h hd hd' (show 0 < 1/d by positivity) (by rw [one_div_mul_cancel hd.ne'])
    (thermal_cube hT hd hθ ht)
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)] at hu
  let f := ⌊κ*√d/T⌋₊
  have hm : κ*√d < ((f:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hf : 1 ≤ f := by
    by_contra! he
    rw [show f = 0 by omega,Nat.cast_zero] at hm
    linarith
  exact ⟨f,hf,(le_div_iff₀ hT).mp (Nat.floor_le (by positivity)),by linarith⟩

lemma amplitude (hA : 0 < A) (hd : 0 < d) (hf : κ/2*√d ≤ (f:ℝ)*T) :
    κ/2/(11520*A*Real.pi^2) ≤ Cord.amplitude (A/√d) d T f := by
  have hp := Real.pi_pos
  rw [Cord.amplitude,mul_assoc (11520:ℝ) (A/√d) d,show A/√d*d = A*√d by field_simp;rw [Real.sq_sqrt hd.le]]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ 11520*A*Real.pi^2 by positivity)]

lemma warm (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B θ d₀ a : ℝ, 1 ≤ B ∧ 0 < θ ∧ 0 < d₀ ∧ 0 < a ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → Cord.Earn v d T a := by
  obtain ⟨B,θ,A,κ,d₁,hB,hθ,hA,hκ,h₁,h⟩ := Bundles.bound hv hi
  obtain ⟨d₂,h₂,hf⟩ := Bundles.count hθ hκ
  have ha := zero_lt_one.trans_le hA
  have hp := Real.pi_pos
  refine ⟨B,θ,min d₁ d₂,κ/2/(11520*A*Real.pi^2),hB,hθ,by positivity,by positivity,?_⟩
  intro d T hd hd' hT ht
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have ht' := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) hd) hT
  obtain ⟨f,hf₀,hu,hl⟩ := hf hd hd₂ ht' ht
  have he := h d T f hd hd₁ hT ht hf₀ hu
  unfold Cord.Earn at *
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with L hh hL n hn hn'
  exact (hh n hn hn').tighten hL (mul_le_mul_of_nonneg_right (amplitude ha hd hl) hd.le)

end Bulk.Bundles
