module

public import Gas.CycleSplit
import all Gas.CycleSplit
import BoseGas2D.Gas.LoopGasSplit

/-! # Averaging both interactions in the insertion of a whole cycle -/
public section

open MeasureTheory Finset
open scoped ENNReal Nat
open BoseGas2D.Gas BoseGas2D.Gas.Disk
namespace Bulk
variable {S : Type*} {E : S → S → ℝ}
variable [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞}

theorem mean_cycle_term (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (h0 : ∀ w w', 0 ≤ E w w')
    (hs : ∀ w w', E w w' = E w' w)
    {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 0 ≤ e)
    (heE : ∀ a b : Fin k, a ≠ b →
      ∫⁻ u, links M (finRotate k) u * ENNReal.ofReal (E (u a) (u b))
      ∂(Measure.pi fun _ => ν) ≤
      (∫⁻ u, links M (finRotate k) u ∂Measure.pi fun _ => ν) * ENNReal.ofReal e)
    (hfin : (∫⁻ u, links M (finRotate k) u ∂Measure.pi fun _ => ν) ≠ ∞)
    {b : ℝ} (hb : 0 ≤ b)
    (hmean : ∀ a : Fin k, ∀ y, ∫⁻ u, links M (finRotate k) u * ENNReal.ofReal (E (u a) y)
      ∂(Measure.pi fun _ => ν) ≤
      (∫⁻ u, links M (finRotate k) u ∂Measure.pi fun _ => ν) * ENNReal.ofReal b) (n : ℕ) :
    (∫⁻ u, links M (finRotate k) u ∂Measure.pi fun _ => ν) *
      ENNReal.ofReal (Real.exp (-(k ^ 2 * e + k * n * b))) * part ν M E n ≤
      cycleTerm ν M E n k := by
  let D := links M (finRotate k)
  let μ := Measure.pi fun _ : Fin k => ν
  have hD : Measurable D := measurable_links hM _
  unfold cycleTerm
  have hm : Measurable fun v : Fin n → S => (∑ σ : Equiv.Perm (Fin n), links M σ v) *
      ENNReal.ofReal (Real.exp (-pairSum E v)) :=
    (Finset.measurable_fun_sum _ fun σ _ => measurable_links hM σ).mul
      ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  unfold part
  rw [mul_left_comm _ (n ! : ℝ≥0∞)⁻¹, ← lintegral_const_mul _ hm]
  refine mul_le_mul_right (lintegral_mono fun v => ?_) _
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  let A := fun u : Fin k → S => ∑ a, ∑ i, E (u a) (v i)
  have ha : ∀ a : Fin k, ∀ i, Measurable fun u : Fin k → S => E (u a) (v i) :=
    fun a i => hE.comp (f := fun u : Fin k → S => (u a, v i))
      ((measurable_pi_apply a).prodMk measurable_const)
  have hm' : Measurable A := Finset.measurable_fun_sum _ fun a _ =>
    Finset.measurable_fun_sum _ fun i _ => ha a i
  have hma : ∫⁻ u, D u * ENNReal.ofReal (A u) ∂μ ≤
      (∫⁻ u, D u ∂μ) * ENNReal.ofReal (k * n * b) := by
    have eq : ∀ u, ENNReal.ofReal (A u) = ∑ a, ∑ i, ENNReal.ofReal (E (u a) (v i)) := by
      intro u
      unfold A
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => h0 _ _)]
      exact sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => h0 _ _
    simp_rw [eq, Finset.mul_sum]
    erw [lintegral_finsetSum _ fun a _ =>
      Finset.measurable_fun_sum _ fun i _ => hD.mul (ha a i).ennreal_ofReal]
    refine (sum_le_sum (g := fun _ => ∑ _i : Fin n, (∫⁻ u, D u ∂μ) * ENNReal.ofReal b)
      (fun a _ => ?_)).trans_eq ?_
    · erw [lintegral_finsetSum _ fun i _ => hD.mul (ha a i).ennreal_ofReal]
      exact sum_le_sum fun i _ => hmean a (v i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    ring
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
  have hb0 (u) : 0 ≤ B u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _ _
  have ha0 (u) : 0 ≤ A u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _
  have hmb : ∫⁻ u, D u * ENNReal.ofReal (B u) ∂μ ≤
      (∫⁻ u, D u ∂μ) * ENNReal.ofReal (k ^ 2 * e) := by
    have eq : ∀ u, ENNReal.ofReal (B u) = ∑ a, ∑ i, ENNReal.ofReal (P a i u) := by
      intro u
      unfold B
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => hn _ _ _)]
      exact sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _ _ _
    simp_rw [eq, Finset.mul_sum]
    erw [lintegral_finsetSum _ fun a _ =>
      Finset.measurable_fun_sum _ fun i _ => hD.mul (hp a i).ennreal_ofReal]
    refine (sum_le_sum (g := fun _ => ∑ _i : Fin k, (∫⁻ u, D u ∂μ) * ENNReal.ofReal e)
      (fun a _ => ?_)).trans_eq ?_
    · erw [lintegral_finsetSum _ fun i _ => hD.mul (hp a i).ennreal_ofReal]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : a = i
      · simp [P,hi]
      · simp only [P,ite_eq_right hi]
        exact heE a i hi
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sq,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    ring
  have hav : ∫⁻ u, D u * ENNReal.ofReal (B u + A u) ∂μ ≤
      (∫⁻ u, D u ∂μ) * ENNReal.ofReal (k ^ 2 * e + k * n * b) := by
    simp_rw [fun u => ENNReal.ofReal_add (hb0 u) (ha0 u), mul_add]
    erw [lintegral_add_left (hD.mul hmB.ennreal_ofReal),
      ENNReal.ofReal_add (by positivity) (by positivity),mul_add]
    exact add_le_add hmb hma
  have h := jensen_lower hD (hmB.add hm') (fun u => add_nonneg (hb0 u) (ha0 u))
    (by positivity) hfin hav
  refine (mul_le_mul_left h _).trans ?_
  erw [← lintegral_mul_const _ (hD.mul (hmB.add hm').neg.exp.ennreal_ofReal)]
  refine lintegral_mono fun u => ?_
  simp only [Pi.mul_apply, Pi.neg_apply, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [pairSum_sum_elim hs]
  change -(B u + A u) + -pairSum E v ≤ -(pairSum E v + 2⁻¹ * B u + A u)
  linarith [hb0 u]

end Bulk
