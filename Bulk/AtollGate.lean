module

public import Bulk.AtollPort
public import Bulk.GateBound

/-! # Exposure and separation for real segments in the enlarged density band -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atoll
open MeasureTheory Finset
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Bay (Paths)
open Quay (sample)
open Pier (size)
open Cane (Separated)
open Metric (ball)
open Channel (Scale dilute)
open Firth (depth cheap)

variable {v : Space → ℝ≥0∞} {L T d b x R A H c δ θ C ε α η K I B D M u ρ X : ℝ}
    {n m j k q : ℕ} {O : Fin m → Space} {y z o : Space}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {P : Scale ρ}


theorem gate (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hρ : 0 < ρ) :
    ∃ ζ δ A x c J : ℝ, 0 < ζ ∧ 0 < δ ∧ δ ≤ 1 ∧ 4 ≤ A ∧ 0 < x ∧ 0 < c ∧ 2*A ≤ J ∧
    ∀ X : ℝ, J ≤ X → ∃ H D : ℝ, 0 < H ∧ 0 < D ∧
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ k : ℕ, (k+1:ℕ)*P.ratio ≤ δ →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b r : ℝ),
      Cape.Band P.d P.T ε L n → 0 < m → 0 < b → b ≤ 1/√P.d → P.d*b^3 = ζ →
      3*r ≤ 2*(X/√P.d) → Separated L (X/√P.d) O → (∀ i, ball (O i) (A/√P.d) ⊆ cell L) →
      ∀ᶠ j : ℕ in atTop, sample hv hL P.T n j
        (Gate.miss L (Porch.tick P.T j) (A/√P.d) (X/√P.d) r (1/√P.d) H b
          (x*(m/√P.d)) (D*(m/√P.d)) O (k+1)) ≤
        5*(fac (-(c*size m P.d P.T))*Surf.Z v L P.T n) := by
  obtain ⟨ζ,A,x,c,δ,hζ,hA,hx,hc,hδ,hp⟩ := port hv hi he he' hρ
  obtain ⟨B,A₁,C,hB,hA₁,hC,hf⟩ := Porch.bound hv hi
  refine ⟨ζ,min δ 1,A,x/2,min (2*strength v) c,max (2*A) A₁,
    hζ,by positivity,min_le_right ..,hA,by positivity,by positivity,le_max_left ..,?_⟩
  intro X hX
  obtain ⟨h₃,hX₁⟩ := max_le_iff.mp hX
  have hX₀ := hA₁.trans_le hX₁
  let D := C*X^3+1
  let H := 2*(Porch.total ζ*D)/(x/2)
  have hD : 0 < D := by unfold D;positivity
  have hH : 0 < H := by have := Porch.total_pos hζ;unfold H;positivity
  refine ⟨H,D,hH,hD,?_⟩
  filter_upwards [hp,cheap ρ hB] with P hp' ht k hk
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk
  have hd := P.pos
  filter_upwards [hp' k hk₁,hf P.d P.T hd ht.1 ht.2 P.lo,eventually_ge_atTop (1/√P.d)]
    with L hl hu hL₀ hL n m O b r hn hm hb hb' hb₃ hr ho hO
  have h₄ : 2*(A/√P.d) ≤ X/√P.d := by rw [← mul_div_assoc];gcongr
  have h₅ : 2*(A/√P.d)+1/√P.d ≤ 2*(X/√P.d) := by
    rw [← mul_div_assoc,← add_div,← mul_div_assoc];gcongr;linarith
  have hx' := hl hL n m O b hn hm hb hb' hb₃.le (Dock.shrinks ho h₄) hO
  rw [show x*(m/√P.d) = 2*(x/2*(m/√P.d)) by ring] at hx'
  exact Gate.combine hv hL P.hot hb (hb'.trans hL₀) hH ho (by positivity) hr h₅ (by positivity)
    (by unfold H;field_simp;rfl) hd (hu hL P.hot n m (k+1) X b ζ O hn.1.1.2.1 hX₁ ho
      (by rw [period];exact hk₂) hb hζ hb₃.ge) hx'

end Bulk.Atoll
