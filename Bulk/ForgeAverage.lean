module

public import Bulk.ForgeFence

/-! # Expected fee on one string -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay (Paths)
open Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}
variable {U₁ U₂ : Finset Space} {π : Perm (Fin n)}


def quota (b M D β t : ℝ) := price β b M D * (4*√t)

lemma quota_nn (hb : 0 < β) (hd : 0 ≤ D) (hs : 0 < b) (hm : 0 < M) (t : ℝ) :
    0 ≤ quota b M D β t := mul_nonneg (price_nn hb hd hs hm) (by positivity)

lemma average (hh : 0 < h) (hh' : h ≤ 1) (hL : 2*√(1+n*duration h j) < L)
    (hs : 0 < b) (hl : b ≤ L) (hm : 0 < M)
    (h₁ : Fence L b D x U₁) (h₂ : Fence L b D y U₂)
    (hp : Smooth L h B x y μ) :
    ∫⁻ P, fee L h U₁ U₂ P ∂μ ≤
      ENNReal.ofReal B * ENNReal.ofReal (quota b M D (duration h j) (n*duration h j)) := by
  have hd := (Nat.cast_nonneg U₁.card).trans h₁.card
  have he := duration_pos hh j
  have hx (u : Fin (j+1)) := bill_nn (n:=n) he (phase_nn hh u) (phase_le hh u) hd hs hm
  unfold fee
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hq (u : Fin (j+1)) (i : Fin n) :
      (∫⁻ P, ∑ w : Fin n, ∑ z ∈ face (duration h j) (phase h u) w U₁ U₂,
        hop L (age (duration h j) (phase h u) w+1) (P i u) z ∂μ) ≤
        ∑ w, ENNReal.ofReal B * ENNReal.ofReal (bill (duration h j) (phase h u) b M D i w) := by
    rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_sum _ fun _ _ => by fun_prop)]
    exact sum_le_sum fun w _ => one hh hL hs hl hm h₁ h₂ hp u i w
  rw [lintegral_finsetSum _ (fun _ _ => Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => by fun_prop)]
  refine le_trans (mul_le_mul_right (sum_le_sum fun u _ => le_trans (le_of_eq
    (lintegral_finsetSum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
      Finset.measurable_sum _ fun _ _ => by fun_prop)) (sum_le_sum fun i _ => hq u i)) _) ?_
  simp only [← Finset.mul_sum]
  rw [mul_left_comm]
  apply mul_le_mul_right
  have hu (u : Fin (j+1)) (i : Fin n) := sum_nonneg (s:=univ) fun w _ => hx u i w
  have hu' (u : Fin (j+1)) := sum_nonneg (s:=univ) fun i _ => hu u i
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hx _ _ w),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hu _ i),
    ← ENNReal.ofReal_sum_of_nonneg (fun u _ => hu' u),← ENNReal.ofReal_mul hh.le]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
    bill_sum he (phase_nn hh u) (phase_le hh u) n b M hd) hh.le) ?_
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (phase_root hh hh' n j) (price_nn he hd hs hm)

end Bulk.Forge
