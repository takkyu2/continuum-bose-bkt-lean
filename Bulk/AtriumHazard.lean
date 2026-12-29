module

public import Bulk.ArcadeChange

/-! # Spatial integrals of the local exposure and its exceptional set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atrium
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
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}
open Dial
variable {D₁ κ₀ : ℝ}
open Arcade


lemma visit_mass (hL : 0 < L) (hh : 0 < h) (r : ℝ) (i : Fin n) (Q : Estuary.Leg j) :
    (∫⁻ x, ENNReal.ofReal (Cabin.visit L h r x i Q) ∂box L) ≤ ((j+1:ℕ):ℝ≥0∞) := by
  simp only [Cabin.visit,ENNReal.ofReal_sum_of_nonneg (fun _ _ => focus_nn ..)]
  rw [lintegral_finsetSum _ (fun u _ => show Measurable (fun x =>
    ENNReal.ofReal (focus L r (age (duration h j) (Inward.phase h u) i) x (Q u))) from
      (measure_focus measurable_id measurable_const _ _ _).ennreal_ofReal)]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ≥0∞)) ?_) (by simp)
  intro u _
  have ht := age_nn (duration_pos hh j) (phase_nn hh u) (phase_le hh u) i
  refine le_trans ?_ (lintegral_hop hL (add_pos_of_nonneg_of_pos ht zero_lt_one) (Q u)).le
  refine lintegral_mono fun x => ?_
  rw [Inward.swap]
  unfold focus
  split
  · exact ENNReal.ofReal_toReal_le
  simp

@[fun_prop] lemma visit_meas (L h r : ℝ) (i : Fin n) (Q : Estuary.Leg j) :
    Measurable (fun x => Cabin.visit L h r x i Q) :=
  Finset.measurable_sum _ fun _ _ => measure_focus measurable_id measurable_const _ _ _

lemma hazard_mass (hL : 0 < L) (hh : 0 < h) (r : ℝ) (n : ℕ) (E : Paths m j) :
    (∫⁻ x, ENNReal.ofReal (hazard L h r n x E) ∂box L) ≤
      ENNReal.ofReal (m * (n * duration h j)) := by
  have h₁ (i : Fin n) (x : Space) :
      0 ≤ ∑ w, h * Cabin.visit L h r x i (E w) :=
    sum_nonneg fun _ _ => mul_nonneg hh.le (visit_nn ..)
  simp only [hazard,ENNReal.ofReal_sum_of_nonneg (fun i _ => h₁ i _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hh.le (visit_nn ..)),
    ENNReal.ofReal_mul hh.le]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  have he (i : Fin n) : (∫⁻ x, ∑ w, ENNReal.ofReal h *
      ENNReal.ofReal (Cabin.visit L h r x i (E w)) ∂box L) ≤
      (m:ℝ≥0∞) * (ENNReal.ofReal h * ((j+1:ℕ):ℝ≥0∞)) := by
    rw [lintegral_finsetSum _ (fun w _ => by fun_prop)]
    refine le_trans (sum_le_sum (g:=fun _ => ENNReal.ofReal h * ((j+1:ℕ):ℝ≥0∞)) ?_) (by simp)
    intro w _
    rw [lintegral_const_mul _ (by fun_prop)]
    exact mul_le_mul_right (visit_mass hL hh r i (E w)) _
  refine le_trans (sum_le_sum (fun i _ => he i)) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,duration]
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact le_of_eq (by ring)

end Bulk.Atrium
