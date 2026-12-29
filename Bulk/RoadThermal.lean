module

public import Bulk.RoadAverage

/-! # Uniform lower bounds on the exponential rate on the thermal scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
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
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


lemma dilute (hA : 0 < A) (hJ : 0 < H) (hc : 0 < C) (hP : 0 < M) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d T : ℝ} {k : ℕ}, 0 < d → d ≤ d₀ → 0 < T →
    (√T)^3 ≤ A*d → k*(1/T)*d ≤ 1 → H*√d ≤ 1 ∧ k*(H*√d) ≤ 1/2 ∧
      ∀ m, m*M ≤ C*Pier.size m d T := by
  let ε := min (1/2/H) (C/M)
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨d₁,h₁,h⟩ := small_cube (show 0 < A^2 by positivity) he
  refine ⟨min d₁ ((1/H)^2),by positivity,?_⟩
  intro d T k hd hd' ht ht' hk
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have hu := h hd hd₁ (show 0 < 1/d by positivity) (by rw [one_div_mul_cancel hd.ne'])
    (thermal_cube ht hd hA ht')
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,← mul_div_assoc,mul_one] at hu
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hu
  refine ⟨(le_div_iff₀' hJ).mp (Real.sqrt_le_iff.mpr ⟨by positivity,hd₂⟩),?_,?_⟩
  · calc
      _ = ((k:ℝ)*(1/T)*d)*((T/√d)*H) := by
        field_simp;rw [Real.sq_sqrt hd.le]
      _ ≤ 1/2 := (mul_le_of_le_one_left (by positivity) hk).trans ((le_div_iff₀ hJ).mp h₂)
  intro m
  have h₄ := (div_le_div_iff₀ (by positivity) hP).mp h₃
  unfold Pier.size
  have h₅ : M ≤ C*(d/T*(1/√d)) := by
    have he : C*(d/T*(1/√d)) = C*√d/T := by
      rw [show d/T*(1/√d) = √d/T by field_simp;rw [Real.sq_sqrt hd.le],← mul_div_assoc]
    rw [he,le_div_iff₀ ht]
    linarith
  convert mul_le_mul_of_nonneg_left h₅ (show 0 ≤ (m:ℝ) by positivity) using 1
  ring

end Bulk.Road
