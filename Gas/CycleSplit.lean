module

public import Gas.Insert
import BoseGas2D.Gas.LoopGasSplit

/-!
# The cost for each length in the cycle recursion

The old paths are arbitrary. The estimate assumes a bound for the new
pairs and a bound for the mixed interaction averaged on each leg.
-/
public section

open MeasureTheory Finset
open scoped ENNReal Nat
namespace BoseGas2D.Gas.Disk
variable {S : Type*} {E : S → S → ℝ}

theorem pairSum_le_sq {e : ℝ} (he : 0 ≤ e) (hE : ∀ u v, E u v ≤ e) {k : ℕ}
    (w : Fin k → S) : pairSum E w ≤ k ^ 2 * e := by
  have h : (∑ i, ∑ j, if i = j then 0 else E (w i) (w j)) ≤
      ∑ _ : Fin k, ∑ _ : Fin k, e :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> [exact he; exact hE _ _]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold pairSum
  linarith [show 0 ≤ (k : ℝ) ^ 2 * e by positivity]

variable [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞}

/-- The exact term for the cycle through a distinguished label, before division
by the total particle number. -/
noncomputable def cycleTerm (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (n k : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ v : Fin n → S,
    (∑ σ : Equiv.Perm (Fin n), links M σ v) *
      ∫⁻ u : Fin k → S, links M (finRotate k) u *
        ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v)))
          ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν)

theorem sum_cycleTerm (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, cycleTerm ν M E (n - k) k = (n : ℝ≥0∞) * part ν M E n :=
  (part_sorted hM hE n).symm

theorem insert_cycle_term (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (h0 : ∀ w w', 0 ≤ E w w')
    (hs : ∀ w w', E w w' = E w' w)
    {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 0 ≤ e) (heE : ∀ w w', E w w' ≤ e)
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
  have h := jensen_lower hD hm' (fun u => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _)
    (by positivity) hfin hma
  rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_left_comm _ (ENNReal.ofReal (Real.exp (-(k ^ 2 * e)))) _, mul_assoc]
  refine (mul_le_mul_right (mul_le_mul_left h _) _).trans ?_
  rw [mul_comm]
  erw [← lintegral_mul_const _ (hD.mul hm'.neg.exp.ennreal_ofReal),
    ← lintegral_mul_const _ ((hD.mul hm'.neg.exp.ennreal_ofReal).mul_const _)]
  refine lintegral_mono fun u => ?_
  simp only [Pi.mul_apply, Pi.neg_apply, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [pairSum_sum_elim hs]
  unfold A
  linarith [pairSum_le_sq he heE u]

end BoseGas2D.Gas.Disk
