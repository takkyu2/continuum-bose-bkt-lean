module

public import Mathlib

/-! # Positive definite functions on the line with entire extensions -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped Nat

namespace BoseGas2D.Gas.Analytic

def Form {ι : Type} [Fintype ι] (a x : ι → ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * f (x i - x j + s)

def Positive (f : ℝ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a x : ι → ℝ), 0 ≤ Form a x f 0

theorem Positive.at_zero {f : ℝ → ℝ} (h : Positive f) : 0 ≤ f 0 := by
  simpa [Form] using h (fun _ : Unit => 1) (fun _ => 0)

theorem Positive.pair {f : ℝ → ℝ} (h : Positive f) {ι : Type} [Fintype ι] (a x : ι → ℝ)
    (s : ℝ) : Form a x f s + Form a x f (-s) ≤ 2 * Form a x f 0 := by
  have H := h (Sum.elim a fun i => -a i) (Sum.elim x fun i => x i + s)
  simp only [Form, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_zero,
    add_sub_add_right_eq_sub, add_sub_right_comm, sub_add_eq_sub_sub, sub_add_cancel, mul_neg,
    neg_mul, neg_neg, sum_neg_distrib, sum_add_distrib] at H
  simp only [Form, add_zero, ← sub_eq_add_neg]
  linarith

theorem curvature {F G : ℝ → ℝ} {a : ℝ}
    (hd : ∀ s, HasDerivAt F (G s) s) (hd' : HasDerivAt G a 0)
    (hm : ∀ s, F s + F (-s) ≤ 2 * F 0) : a ≤ 0 := by
  by_contra! ha
  have hpos := hd'.tendsto_slope.eventually (lt_mem_nhds ha)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (mem_nhdsWithin_iff_eventually.mp hpos)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F G hs hc.continuousOn fun x _ => hd x
  obtain ⟨y, hy, he'⟩ := exists_hasDerivAt_eq_slope F G (neg_lt_zero.mpr hs)
    hc.continuousOn fun y _ => hd y
  have hx' : 0 < slope G 0 x := h (y := x) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.trans hsr) hx.1.ne'
  have hy' : 0 < slope G 0 y := h (y := y) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg hy.2]; linarith [hy.1]) hy.2.ne
  rw [slope_def_field, sub_zero, lt_div_iff₀ hx.1, zero_mul] at hx'
  rw [slope_def_field, sub_zero, lt_div_iff_of_neg hy.2, zero_mul] at hy'
  rw [eq_div_iff (by linarith : s - 0 ≠ 0)] at he
  rw [eq_div_iff (by linarith : 0 - -s ≠ 0)] at he'
  linarith only [hm s, he, he', mul_pos (show 0 < G x - G y by linarith) hs]

theorem form_deriv {ι : Type} [Fintype ι] (a x : ι → ℝ) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (s : ℝ) :
    HasDerivAt (Form a x f) (Form a x g s) s := by
  unfold Form
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  simpa only [Function.comp_def, mul_one] using
    ((hf (x i - x j + s)).comp s ((hasDerivAt_id' s).const_add (x i - x j))).const_mul (a i * a j)

theorem Positive.deriv {f g h : ℝ → ℝ} (hp : Positive f)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t) :
    Positive (fun x => -h x) := by
  intro ι _ a x
  have he := curvature (form_deriv a x hf) (form_deriv a x hg 0) (hp.pair a x)
  simpa [Form, sum_neg_distrib] using neg_nonneg.mpr he

theorem diff {F : ℂ → ℂ} (hf : Differentiable ℂ F) (n : ℕ) :
    Differentiable ℂ (iteratedDeriv n F) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem signs {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hp : Positive fun x => (F x).re) (k : ℕ) :
    Positive (fun x => (-1 : ℝ) ^ k * (iteratedDeriv (2 * k) F (x : ℂ)).re) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h (m : ℕ) (x : ℝ) : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ k * (iteratedDeriv m F (t : ℂ)).re)
        ((-1 : ℝ) ^ k * (iteratedDeriv (m+1) F (x : ℂ)).re) x := by
      rw [iteratedDeriv_succ]
      exact (DifferentiableAt.hasDerivAt (diff hf m (x : ℂ))).real_of_complex.const_mul _
    simp only [Nat.mul_succ, pow_succ, mul_neg_one, neg_mul]
    intro ι _ a x
    exact Positive.deriv (f := fun t => (-1 : ℝ) ^ k * (iteratedDeriv (2*k) F (t : ℂ)).re)
      (fun a' x' => ih a' x') (h (2*k)) (h (2*k+1)) a x

theorem imaginary {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hp : Positive fun x => (F x).re) (s : ℝ) :
    2 * (F 0).re ≤ (F (s * Complex.I)).re + (F (-(s * Complex.I))).re := by
  let z := (s : ℂ) * Complex.I
  let a (n : ℕ) := ((n ! : ℂ)⁻¹ * ((z ^ n + (-z) ^ n) * iteratedDeriv n F 0))
  have ha : HasSum a (F z + F (-z)) := by
    refine ((Complex.hasSum_taylorSeries_of_entire hf 0 z).add
      (Complex.hasSum_taylorSeries_of_entire hf 0 (-z))).congr_fun (fun n => ?_)
    simp [a, add_mul, mul_add]
  have hn : ∀ n, 0 ≤ (a n).re := by
    intro n
    rcases Nat.even_or_odd n with ⟨k,hk⟩|ho
    · rw [← two_mul] at hk
      subst n
      have hp' : 0 ≤ (-1 : ℝ) ^ k * (iteratedDeriv (2*k) F 0).re := by
        simpa [Form] using signs hf hp k (fun _ : Unit => 1) (fun _ => 0)
      have hz : z ^ (2*k) = (((s ^ 2) ^ k * (-1 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [pow_mul]
        unfold z
        rw [mul_pow, Complex.I_sq, mul_pow]
        push_cast
        rfl
      have e : Even (2*k) := even_two_mul k
      unfold a
      rw [e.neg_pow, hz, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
        ← Complex.ofReal_add, Complex.re_ofReal_mul, ← two_mul, mul_assoc, mul_assoc]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) hp'))
    · simp [a, ho.neg_pow]
  have hs : Summable (fun n => (a n).re) := (ha.map Complex.reCLM.toAddMonoidHom Complex.continuous_re).summable
  have h := hs.le_tsum 0 (fun n _ => hn n)
  rw [← Complex.re_tsum ha.summable, ha.tsum_eq, Complex.add_re] at h
  simpa [a, z, two_mul, add_mul] using h

end BoseGas2D.Gas.Analytic
