module

public import Bulk.GateCombine

/-! # An exponential supply bound for separated balls and arbitrary confinement radii -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gate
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


set_option maxHeartbeats 500000 in
theorem bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B d₀ θ ζ δ A x c J : ℝ, 1 ≤ B ∧ 0 < d₀ ∧ 0 < θ ∧ 0 < ζ ∧ 0 < δ ∧
    4 ≤ A ∧ 0 < x ∧ 0 < c ∧ 2*A ≤ J ∧
    ∀ X : ℝ, J ≤ X → ∃ H D : ℝ, 0 < H ∧ 0 < D ∧
    ∀ (d T : ℝ) (k : ℕ), 0 < d → d ≤ d₀ → B*d ≤ T → (√T)^3 ≤ θ*d → (k+1:ℕ)*(1/T)*d ≤ δ →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n m : ℕ) (O : Fin m → Space) (b r : ℝ),
      d*L^3/2 ≤ n → (n:ℝ) ≤ d*L^3 → 0 < m → 0 < b → b ≤ 1/√d → d*b^3 = ζ →
      3*r ≤ 2*(X/√d) → Cane.Separated L (X/√d) O → (∀ j, Metric.ball (O j) (A/√d) ⊆ cell L) →
      ∀ᶠ j in atTop, sample hv hL T n j
        (miss L (tick T j) (A/√d) (X/√d) r (1/√d) H b (x*(m/√d)) (D*(m/√d)) O (k+1)) ≤
          5*(fac (-(c*Pier.size m d T))*Surf.Z v L T n) := by
  obtain ⟨B,d₀,θ,ζ,A,x,c,hB,hd₀,hθ,hζ,hA,hx,hc,h⟩ := Port.bound hv hi
  obtain ⟨δ,hδ,hp⟩ := h 1 one_pos le_rfl
  obtain ⟨B₁,A₁,C,hB₁,hA₁,hC,he⟩ := Porch.bound hv hi
  have hz := critical_pos
  let B' := max B B₁
  have hB' : 1 ≤ B' := hB.trans (le_max_left ..)
  have hB₀ := zero_lt_one.trans_le hB'
  refine ⟨B',min d₀ (1/B'),min θ (1/critical),ζ,min δ 1,A,x/2,min (2*strength v) c,
    max (2*A) A₁,hB',by positivity,by positivity,hζ,by positivity,hA,by positivity,by positivity,
    le_max_left ..,?_⟩
  intro X hX
  have hX₁ := (le_max_right _ _).trans hX
  have hX₀ := hA₁.trans_le hX₁
  let D := C*X^3+1
  let H := 2*(Porch.total ζ*D)/(x/2)
  have hD : 0 < D := by unfold D;positivity
  have hH : 0 < H := by have := total_pos hζ;unfold H;positivity
  refine ⟨H,D,hH,hD,?_⟩
  intro d T k hd hd' ht ht' hk
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk
  have hd₃ : B'*d ≤ 1 := (mul_comm _ _).le.trans ((le_div_iff₀ hB₀).mp hd₂)
  have ht₀ := mul_le_mul_of_nonneg_right (show B ≤ B' from le_max_left ..) hd.le
  have ht₁ := mul_le_mul_of_nonneg_right (show B₁ ≤ B' from le_max_right ..) hd.le
  have h₁ := ht'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hd.le)
  have h₂ := ht'.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hd.le)
  have hcr : critical*(√T)^3 ≤ d := by
    refine (mul_le_mul_of_nonneg_left h₂ hz.le).trans ?_
    rw [← mul_assoc, mul_one_div,div_self hz.ne',one_mul]
  filter_upwards [hp d T k hd hd₁ (ht₀.trans ht) h₁ hk₁,
    he d T hd (ht₁.trans hd₃) (ht₁.trans ht) hcr,eventually_ge_atTop (1/√d)] with L hl hu hL₀
  intro hL hT n m O b r hn hn' hm hb hb' hb₃ hr ho hO
  have h₃ := (le_max_left _ _).trans hX
  have h₄ : 2*(A/√d) ≤ X/√d := by rw [← mul_div_assoc];gcongr
  have h₅ : 2*(A/√d)+1/√d ≤ 2*(X/√d) := by
    rw [← mul_div_assoc,← add_div,← mul_div_assoc];gcongr;linarith
  have hx' := hl hL hT n m O b hn hn' hm hb hb' hb₃.le (Dock.shrinks ho h₄) hO
  rw [show x*(m/√d) = 2*(x/2*(m/√d)) by ring] at hx'
  exact combine hv hL hT hb (hb'.trans hL₀) hH ho (by positivity) hr h₅ (by positivity)
    (by unfold H;field_simp;rfl) hd (hu hL hT n m (k+1) X b ζ O hn' hX₁ ho hk₂ hb hζ hb₃.ge) hx'

end Bulk.Gate
