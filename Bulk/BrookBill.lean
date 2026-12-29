module

public import Bulk.BrookSelf

/-! # Total cost of self-interaction from the row estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.LoopBounds
open Finset

lemma pairs_bound {S : Type} [MeasurableSpace S] {E : S → S → ℝ}
    {ν : Measure (Fin k → S)} {D : (Fin k → S) → ℝ≥0∞}
    (hD : Measurable D) (hE : Measurable (Function.uncurry E)) (h0 : ∀ x y, 0 ≤ E x y)
    {e : ℝ} (f : Fin k → Fin k → ℝ) (hf : ∀ a i, 0 ≤ f a i) (hsum : ∀ a, ∑ i, f a i ≤ e)
    (heE : ∀ a b : Fin k, a ≠ b →
      ∫⁻ u, D u * ENNReal.ofReal (E (u a) (u b)) ∂ν ≤
      (∫⁻ u, D u ∂ν) * ENNReal.ofReal (f a b)) :
    ∫⁻ u, D u * ENNReal.ofReal (pairSum E u) ∂ν ≤
      (∫⁻ u, D u ∂ν) * ENNReal.ofReal (2⁻¹ * (k * e)) := by
  let P := fun a b : Fin k => fun u : Fin k → S => if a = b then 0 else E (u a) (u b)
  have hp a b : Measurable (P a b) := by
    unfold P
    by_cases ha : a = b
    · simp only [ite_eq_left ha]; exact measurable_const
    · simp only [ite_eq_right ha]; exact hE.comp (f := fun u : Fin k → S => (u a,u b)) ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have hn a b u : 0 ≤ P a b u := by unfold P; split <;> [rfl; exact h0 _ _]
  let B := fun u => ∑ a, ∑ b, P a b u
  have hmB : Measurable B := Finset.measurable_fun_sum _ fun a _ =>
    Finset.measurable_fun_sum _ fun i _ => hp a i
  have hmb : ∫⁻ u, D u * ENNReal.ofReal (B u) ∂ν ≤
      (∫⁻ u, D u ∂ν) * ENNReal.ofReal (k * e) := by
    have eq : ∀ u, ENNReal.ofReal (B u) = ∑ a, ∑ i, ENNReal.ofReal (P a i u) := by
      intro u
      unfold B
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => hn _ _ _)]
      exact sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _ _ _
    simp_rw [eq, Finset.mul_sum]
    erw [lintegral_finsetSum _ fun a _ =>
      Finset.measurable_fun_sum _ fun i _ => hD.mul (hp a i).ennreal_ofReal]
    refine (sum_le_sum (g := fun a => ∑ i : Fin k, (∫⁻ u, D u ∂ν) * ENNReal.ofReal (f a i))
      (fun a _ => ?_)).trans ?_
    · erw [lintegral_finsetSum _ fun i _ => hD.mul (hp a i).ennreal_ofReal]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : a = i
      · simp [P,hi]
      · simp only [P,ite_eq_right hi]
        exact heE a i hi
    refine (sum_le_sum (g:=fun _ => (∫⁻ u, D u ∂ν) * ENNReal.ofReal e)
      (fun a _ => ?_)).trans_eq ?_
    · rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf a i)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hsum a)) _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    ring
  have hmb' : ∫⁻ u, D u * ENNReal.ofReal (2⁻¹ * B u) ∂ν ≤
      (∫⁻ u, D u ∂ν) * ENNReal.ofReal (2⁻¹ * (k * e)) := by
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),
      mul_left_comm (D _) (ENNReal.ofReal (2⁻¹:ℝ))]
    erw [lintegral_const_mul _ (hD.mul hmB.ennreal_ofReal),mul_left_comm (∫⁻ u, D u ∂ν)]
    exact mul_le_mul_right hmb _
  exact hmb'

variable (f : Fit p s h)
include f

lemma Fit.self_cost (hv : IsRepulsive v) (hL : 0 < L) (hc : ball o (radius s) ⊆ cell L)
    (hT : 0 < T) (he : j+1 = 2*r) (ht : 2*(r:ℝ)*h = 1/T) (m : ℕ)
    (hk : 0 < k) (hn : 4*p ≤ k*r) :
    (∫⁻ w, loop h j k w * ENNReal.ofReal (pairSum (legEnergy v L h m) w) ∂law o s j k) ≤
      (∫⁻ w, loop h j k w ∂law o s j k) * ENNReal.ofReal (2⁻¹ * (k * (1/T * bill s T v k))) := by
  refine pairs_bound (loop_meas h j k) (measurable_legEnergy hv.measurable L _ m j)
    (legEnergy_nonneg v L f.step.le m) (fun a b => 1/T * tariff s T v a b)
    (fun a b => mul_nonneg (by positivity) (tariff_nn f.pos v a b)) ?_ ?_
  · intro a
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row v a s T) (by positivity)
  intro a b hab
  rw [mass _ _ _ _ hk he]
  exact f.self_pair hv hL hc hT he ht m hn a b hab

end Bulk.Brook
