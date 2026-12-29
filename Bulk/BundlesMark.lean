module

public import Bulk.BundlesPrice
public import Bulk.RoadBound

/-! # Linear growth of the candidate threshold and the marking rate -/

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

set_option maxHeartbeats 400000 in
lemma marked (hX : 0 < X) (hy : 0 < y₀) (hu : 0 < u) (ha : 0 < A)
    (hζ : 0 < ζ) (hM : ((4*c:ℕ):ℝ) ≤ y₀) :
    ∃ J D κ C : ℝ, 0 < J ∧ 0 < D ∧ 0 < κ ∧ J*κ ≤ 1/2 ∧
    ∀ {d b : ℝ} {f : ℕ}, 0 < d → 1 ≤ f → (f:ℝ)*√d ≤ κ → 0 < b → d*b^3 = ζ → ∀ m : ℕ,
      Road.Prices (A/√d) b (D*f) ((4*(c*f):ℕ):ℝ) (J*f*√d)
        (X/2*(m/√d)) (u*(m/√d)) (m*(y₀*f)) (m*(C*f)) m := by
  let J := 24*y₀/(X/2)
  let C := Real.exp 1*(u*J)+y₀
  let D := C*Road.cap A ζ/(X/2)
  let F := Real.exp 1*(u*J^2)
  have hj : 0 < J := by unfold J;positivity
  have hc : 0 < C := by unfold C;positivity
  have hD : 0 < D := by have := Road.cap_pos ha hζ;unfold D;positivity
  have hF : 0 < F := by unfold F;positivity
  have hp : 0 < X/2 := by positivity
  refine ⟨J,D,min ((1/2)/J) (y₀/F),C,hj,hD,by positivity,
    (le_div_iff₀' hj).mp (min_le_left ..),?_⟩
  intro d b f hd hf hf' hb he m
  have hf₀ : 0 < f := hf
  have h₁ : 24*y₀ ≤ X/2*J := (div_le_iff₀' hp).mp le_rfl
  have h₂ : C*Road.cap A ζ ≤ D*(X/2) := (div_le_iff₀ hp).mp le_rfl
  have h₃ : F*(f*√d) ≤ y₀ := (le_div_iff₀' hF).mp (le_min_iff.mp hf').2
  have hx : (0:ℝ) ≤ f := by positivity
  refine Road.prices hd hb he (by positivity) ?_ ?_ ?_ ?_ ?_ m
  · rw [← Nat.mul_assoc,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hM hx
  · linarith only [mul_le_mul_of_nonneg_right h₁ hx]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hx]
  · unfold C;exact le_of_eq (by ring)
  unfold F at h₃
  linarith only [mul_le_mul_of_nonneg_right h₃ hx]

lemma rate (hd : 0 < d) (ht : d ≤ T) (hk : k*(1/T)*d ≤ 1)
    (he : J*κ ≤ 1/2) (hj : 0 < J) (hf : (f:ℝ)*T ≤ κ*√d) :
    J*f*√d ≤ 1 ∧ (k:ℝ)*(J*f*√d) ≤ 1/2 := by
  have hT := hd.trans_le ht
  constructor
  · rw [mul_assoc]
    exact ((mul_le_mul_of_nonneg_left (dilute_factor hd ht hf) hj.le).trans he).trans (by norm_num)
  have hu : f*T/√d ≤ κ := (div_le_iff₀ (by positivity)).mpr hf
  calc
    _ = ((k:ℝ)*(1/T)*d)*(J*(f*T/√d)) := by field_simp;rw [Real.sq_sqrt hd.le]
    _ ≤ J*(f*T/√d) := mul_le_of_le_one_left (by positivity) hk
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu hj.le).trans he

end Bulk.Bundles
