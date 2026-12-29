module

public import BoseGas2D.Gas.LoopGas
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.LoopBoundsChain

/-!
# A volume cost for inserting one closed leg

Use the length-one term of the exact bosonic recursion. A lower tangent of
the Boltzmann factor before integrating keeps the bound useful even if the
mean action of the inserted leg is large. No independence of old particles
is needed.
-/

public section
open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

theorem jensen_lower {D : S → ℝ≥0∞} (hD : Measurable D) {a : S → ℝ}
    (ha : Measurable a) (h0 : ∀ w, 0 ≤ a w) {b : ℝ} (hb : 0 ≤ b)
    (hfin : (∫⁻ w, D w ∂ν) ≠ ∞)
    (hmean : ∫⁻ w, D w * ENNReal.ofReal (a w) ∂ν ≤ (∫⁻ w, D w ∂ν) * ENNReal.ofReal b) :
    (∫⁻ w, D w ∂ν) * ENNReal.ofReal (Real.exp (-b)) ≤
      ∫⁻ w, D w * ENNReal.ofReal (Real.exp (-a w)) ∂ν := by
  let c := ENNReal.ofReal (Real.exp (-b))
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hc)).mp
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_left hmean c))
  erw [← lintegral_mul_const _ hD, ← lintegral_mul_const _ hD,
    ← lintegral_mul_const _ (hD.mul_const _), ← lintegral_mul_const c (hD.mul ha.ennreal_ofReal),
    ← lintegral_add_left (hD.mul_const _),
    ← lintegral_add_right _ ((hD.mul ha.ennreal_ofReal).mul_const _)]
  refine lintegral_mono fun w => ?_
  simp only [Pi.mul_apply, mul_assoc, ← mul_add]
  apply mul_le_mul_right
  dsimp only [c]
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (h0 w),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hb (Real.exp_pos _).le),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (h0 w) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a w)) (Real.exp_pos (-b)).le
  rw [← Real.exp_add, show b - a w + -b = -a w by ring] at h
  linarith

variable [SigmaFinite ν] {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

theorem insert_one (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (h0 : ∀ w w', 0 ≤ E w w')
    (hs : ∀ w w', E w w' = E w' w)
    (hfin : (∫⁻ w, M w w ∂ν) ≠ ∞) {b : ℝ} (hb : 0 ≤ b)
    (hmean : ∀ y, ∫⁻ w, M w w * ENNReal.ofReal (E w y) ∂ν ≤
      (∫⁻ w, M w w ∂ν) * ENNReal.ofReal b) (n : ℕ) :
    (∫⁻ w, M w w ∂ν) * ENNReal.ofReal (Real.exp (-(n * b))) * part ν M E n ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * part ν M E (n + 1) := by
  have hD : Measurable fun w => M w w := hM.comp (f := fun w => (w, w)) (measurable_id.prodMk measurable_id)
  rw [part_sorted hM hE]
  refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => zero_le)
    (Finset.mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ n + 1 from ⟨le_rfl, by omega⟩)))
  simp only [Nat.succ_sub_one]
  have hm : Measurable fun v : Fin n → S => (∑ σ : Equiv.Perm (Fin n), links M σ v) *
      ENNReal.ofReal (Real.exp (-pairSum E v)) :=
    (Finset.measurable_fun_sum _ fun σ _ => measurable_links hM σ).mul
      ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  unfold part
  rw [mul_left_comm _ (n ! : ℝ≥0∞)⁻¹, ← lintegral_const_mul _ hm]
  refine mul_le_mul_right (lintegral_mono fun v => ?_) _
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  let a := fun w => ∑ i, E w (v i)
  have ha : ∀ i, Measurable fun w => E w (v i) :=
    fun i => hE.comp (f := fun w => (w, v i)) (measurable_id.prodMk measurable_const)
  have hm' : Measurable a := Finset.measurable_fun_sum _ fun i _ => ha i
  have hma : ∫⁻ w, M w w * ENNReal.ofReal (a w) ∂ν ≤
      (∫⁻ w, M w w ∂ν) * ENNReal.ofReal (n * b) := by
    have e : ∀ w, ENNReal.ofReal (a w) = ∑ i, ENNReal.ofReal (E w (v i)) :=
      fun w => ENNReal.ofReal_sum_of_nonneg fun i _ => h0 _ _
    simp_rw [e, Finset.mul_sum]
    erw [lintegral_finsetSum _ fun i _ => hD.mul (ha i).ennreal_ofReal]
    refine (Finset.sum_le_sum (fun i _ => hmean (v i))).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_left_comm]
  have h := jensen_lower hD hm' (fun w => sum_nonneg fun i _ => h0 _ _)
    (mul_nonneg (Nat.cast_nonneg _) hb) hfin hma
  have hmix (u : Fin 1 → S) : pairSum E (Sum.elim u v) = pairSum E v + a (u 0) := by
    rw [pairSum_sum_elim hs, Fin.sum_univ_one]
    simp [pairSum, a]
  have hlink (u : Fin 1 → S) : links M (finRotate 1) u = M (u 0) (u 0) := by
    rw [links, Fin.prod_univ_one, Subsingleton.elim (finRotate 1 0) (0 : Fin 1)]
  refine (mul_le_mul_left h _).trans (le_of_eq ?_)
  erw [← lintegral_mul_const _ (hD.mul hm'.neg.exp.ennreal_ofReal)]
  simp_rw [hmix, hlink, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hp := measurable_pi_apply (0 : Fin 1) (X := fun _ => S)
  erw [LoopBounds.lintegral_pi_succ
      ((hD.comp hp).mul ((hm'.comp hp).neg.exp.ennreal_ofReal.const_mul _))]
  refine lintegral_congr fun w => ?_
  rw [LoopBounds.lintegral_pi_zero]
  simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, Fin.cons_zero]
  ring

end BoseGas2D.Gas.Disk
