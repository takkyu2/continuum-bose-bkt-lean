module

public import Bulk.ScreeningLate
public import Bulk.CordTune

/-! # Matching parameters independent of the number of parallel bundles -/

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

lemma repeat_tail (hr : r ≤ 1) (hε : ε ≤ 1) (ht : Route.Tail p c r ε)
    (hf : 1 ≤ f) : Route.Tail (p*f) (c*f) r ε := by
  unfold Route.Tail at *
  let x := (2:ℝ)^(8*p)*(1-r/2)^c
  have hx : 0 ≤ x := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hx' : x ≤ 1 := by unfold x;linarith
  rw [← Nat.mul_assoc, pow_mul, pow_mul (1-r/2), ← mul_pow]
  exact le_trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hx hx' hf).trans (pow_one x).le) (by norm_num)) ht

structure Tune (c : ℕ) (s C A H q y : ℝ) : Prop where
  setup : ∀ f : ℕ, 1 ≤ f → ∃ (p g₀ : ℕ) (η τ γ : ℝ),
    Anvil.Terms (p*f) (c*f) s C A H q η τ ∧ 2*Real.exp (-y) ≤ γ ∧
    ∀ (g : ℕ) [NeZero g], g₀ ≤ g → Vector.MaskBound g p f η γ (Vector.tail 1 f g)
  count : 0 < c
  y_pos : 0 < y
  q_pos : 0 < q
  half : q ≤ 1/2

lemma tune (s C A H : ℝ) : ∃ (c : ℕ) (q y : ℝ), Tune c s C A H q y := by
  obtain ⟨p,η,γ,_,hp,hp',hg,he⟩ := Vector.mask_uniform
  have hm : share s C A H ≤ 1 := min_le_right ..
  let ε := η^4/2
  have hε : 0 < ε := by unfold ε;positivity
  have hε' : ε ≤ 1 := by
    have hw := pow_le_one₀ hp.le hp'.le (n:=4)
    unfold ε
    linarith
  obtain ⟨c,hc,ht⟩ := trials_exist p (by linarith [share_pos s C A H] : 0 < share s C A H/4)
    (by linarith) hε
  let q := min (1/2) (ε/6)
  have hq : 0 < q := by unfold q;positivity
  have hm' : 2*ENNReal.ofReal (3*q) + ENNReal.ofReal ε ≤ ENNReal.ofReal (η^4) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) hε.le]
    apply ENNReal.ofReal_le_ofReal
    have hq' : q ≤ ε/6 := min_le_right ..
    unfold ε at *
    linarith
  let y := 2/γ
  have hy : 0 < y := by unfold y;positivity
  have hy' : 2*Real.exp (-y) ≤ γ := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hg.le
    have h₂ : γ*y = 2 := by unfold y;field_simp
    linarith
  refine ⟨4*c,q,y,?_,by omega,hy,hq,min_le_left ..⟩
  intro f hf
  obtain ⟨g₀,hg₀⟩ := he 1 one_pos f
  refine ⟨p,g₀,η,ε,γ,⟨Nat.mul_pos (by omega) hf,hp.le,hp'.le,hε.le,?_,hm'⟩,hy',hg₀ f⟩
  exact repeat_tail (by linarith) hε' ht hf

end Bulk.Bundles
