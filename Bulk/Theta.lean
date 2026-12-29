module

public import Bulk.Scale
import Bulk.UnfoldLegs

/-! # A uniform bound for the three-dimensional free return density -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Bulk
open LoopBounds

lemma integer_gaussian :
    (∑' a : ℤ, ENNReal.ofReal (Real.exp (-(a:ℝ)^2 / 4))) ≤ ENNReal.ofReal 5 := by
  let f := fun a : ℤ => Real.exp (-(a:ℝ)^2 / 4)
  have hExp : Real.exp (-(3/4)) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.exp_pos _).le
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(3/4)=3 by norm_num, show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul];norm_num]
    nlinarith [show (2.7:ℝ)^3 ≤ (Real.exp 1)^3 from pow_le_pow_left₀
      (by norm_num) (by linarith [Real.exp_one_gt_d9]) _]
  have hmaj (n : ℕ) : f (↑n + 1) ≤ (1/2:ℝ)^n := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hExp n)
    rw [← Real.exp_nat_mul]
    unfold f
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [sq_nonneg ((n:ℝ)-1/2)]
  have hg := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have ha : Summable fun n : ℕ => f (↑n+1) := Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hmaj hg
  have hb : (∑' n : ℕ, f (↑n+1)) ≤ 2 := by
    refine (ha.tsum_le_tsum hmaj hg).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hp : Summable fun n : ℕ => f ↑n := (summable_nat_add_iff 1).mp (by simpa using ha)
  have he : ∀ n : ℕ, f (-(↑n+1)) = f (↑n+1) := by intro n; unfold f; rw [Int.cast_neg,neg_sq]
  have hf : Summable f := Summable.of_nat_of_neg hp ((summable_nat_add_iff 1).mp (by
    simp only [Nat.cast_add,Nat.cast_one,he];exact ha))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => (Real.exp_pos _).le) hf]
  apply ENNReal.ofReal_le_ofReal
  change (∑' i, f i) ≤ _
  rw [← hf.hasSum.nat_add_neg_add_one.tsum_eq]
  simp_rw [he]
  rw [hp.tsum_add ha,hp.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  have : f 0 = 1 := by simp [f]
  linarith

lemma unit_le : traceUnit ≤ 4 := by
  let f := fun a : ℤ => ENNReal.ofReal (Real.exp (-(a:ℝ)^2 / 4))
  let c := (4 * Real.pi)^(-(3/2:ℝ))
  have he (u : Fin 3 → ℤ) : ENNReal.ofReal (heat 1 (0 + period 1 u)) =
      ENNReal.ofReal c * ∏ i, f (u i) := by
    simp only [heat,zero_add,mul_one,Unfold.norm_sq_plane,period,WithLp.ofLp_toLp,one_mul,
      Fin.prod_univ_three,f,c]
    rw [show -((u 0:ℝ)^2 + (u 1:ℝ)^2 + (u 2:ℝ)^2) / 4 =
        (-(u 0:ℝ)^2/4 + -(u 1:ℝ)^2/4) + -(u 2:ℝ)^2/4 by ring,
        Real.exp_add,Real.exp_add,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  unfold pheat
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, ← Unfold.prod_tsum (n := 3) (fun _ => f)]
  refine (mul_le_mul_right (Finset.prod_le_prod' (g := fun _ => ENNReal.ofReal 5)
    (fun i _ => integer_gaussian)) _).trans ?_
  rw [Fin.prod_univ_three, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by unfold c; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold c
  rw [Real.rpow_neg (by positivity),inv_mul_le_iff₀ (by positivity)]
  have h : (3:ℝ) ≤ Real.sqrt (4 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  rw [show (3/2:ℝ) = 1 + 1/2 by ring, Real.rpow_add (by positivity), Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  nlinarith [mul_le_mul (show (12:ℝ) ≤ 4 * Real.pi by linarith [Real.pi_gt_three]) h
    (by norm_num) (by positivity)]

def heatPrice (t L : ℝ) := thermal (1/t) + 1/L^3

lemma heatPrice_pos {t L : ℝ} (ht : 0 < t) (hL : 0 < L) : 0 < heatPrice t L :=
  add_pos (thermal_pos (one_div_pos.2 ht)) (by positivity)

lemma price_order {t L u : ℝ} (ht : 0 < t) (hL : 0 < L)
    (ht' : 1/t ≤ 1) (hL' : 1/L^3 ≤ u) (hu : 1 ≤ u) : heatPrice t L ≤ 2*u := by
  unfold heatPrice thermal
  rw [two_mul]
  exact add_le_add ((Real.rpow_le_one (by positivity) ht' (by norm_num)).trans hu) hL'

lemma price_trace {L t s : ℝ} (hL : 0 < L) (ht : 0 < t) (hs : t ≤ s) :
    pheat L s 0 ≤ ENNReal.ofReal (4 * heatPrice t L) := by
  have h (r : ℝ) (hr : 0 < r) (hb : r ≤ L^2) :
      pheat L r 0 ≤ ENNReal.ofReal (4 * thermal (1/r)) := by
    have h1 := trace_bound (one_div_pos.mpr hr) hL (by rwa [one_div_one_div])
    rw [one_div_one_div] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right unit_le (thermal_pos (one_div_pos.mpr hr)).le))
  rcases le_total t (L^2) with h' | h'
  · refine ((pheat_zero_anti hL ht hs).trans (h t ht h')).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    exact le_add_of_nonneg_right (by positivity)
  · refine ((pheat_zero_anti hL (by positivity) (h'.trans hs)).trans
      (h (L^2) (by positivity) le_rfl)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    have he : thermal (1/L^2) = 1/L^3 := by
      rw [thermal,one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hL.le]
      norm_num
    rw [he]
    exact le_add_of_nonneg_left (thermal_pos (one_div_pos.mpr ht)).le

namespace LoopBounds

lemma mem_cell_sub_period_iff {L : ℝ} (hL : 0 < L) (x : Space) (u : Fin 3 → ℤ) :
    x - period L u ∈ cell L ↔ ∀ i, ⌊x i / L⌋ = u i := by
  rw [Unfold.sub_period_mem_cell_iff hL,funext_iff]

lemma norm_sq_le_of_mem_cell {L : ℝ} {x : Space} (hx : x ∈ cell L) :
    ‖x‖ ^ 2 ≤ 3 * L ^ 2 := by
  rw [Unfold.norm_sq_plane]
  have h i : (x i)^2 ≤ L^2 := pow_le_pow_left₀ (hx i).1 (hx i).2.le 2
  linarith [h 0,h 1,h 2]

end LoopBounds

end Bulk
