-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ArmDefs
public import Bulk.Sausage
public import Bulk.UnfoldLegs
public import BoseGas2D.Gas.LoopBoundsChain

/-!
# Arms with a fixed end as free walks

The integral over the arms from `a` to `z` is the mean over a free Gaussian walk with a last heat
kernel. An event for the first three quarters of the time costs the square root of its probability for
the free walk, and the heat kernel at twice the time is left. Reversal of the time gives the same for
the last three quarters.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.FreePaths

open Sausage (walkLaw heatLaw walkPos shiftSteps spliceSteps)

instance isProbabilityMeasure_heatLaw {h : ℝ} [hh : Fact (0 < h)] :
    IsProbabilityMeasure (heatLaw h) := Sausage.isProbabilityMeasure_heatLaw hh.out

/-- The law of the steps of the free walk with infinitely many steps of length `h`. -/
def freeWalk (h : ℝ) [Fact (0 < h)] : Measure (ℕ → Space) := walkLaw (heatLaw h)

instance {h : ℝ} [Fact (0 < h)] : IsProbabilityMeasure (freeWalk h) := by
  unfold freeWalk; infer_instance

/-! ### Splitting off steps -/

variable {h : ℝ} [hh : Fact (0 < h)]

theorem lintegral_splice (k : ℕ) {F : (ℕ → Space) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂freeWalk h =
      ∫⁻ ω, ∫⁻ ω', F (spliceSteps k (ω, ω')) ∂freeWalk h ∂freeWalk h := by
  unfold freeWalk
  conv_lhs => rw [← Sausage.map_spliceSteps (heatLaw h) k]
  rw [lintegral_map hF (Sausage.measurable_spliceSteps k)]
  exact lintegral_prod _ (hF.comp (Sausage.measurable_spliceSteps k)).aemeasurable

/-- The first step `y` followed by the steps `ω`. -/
def consSteps (y : Space) (ω : ℕ → Space) : ℕ → Space := fun i => if i = 0 then y else ω (i - 1)

theorem spliceSteps_one (ω ω' : ℕ → Space) : spliceSteps 1 (ω, ω') = consSteps (ω 0) ω' := by
  funext i
  unfold spliceSteps consSteps
  by_cases hi : i = 0
  · simp [hi]
  · have : ¬i < 1 := by omega
    simp [hi, this]

theorem walkPos_consSteps (y : Space) (ω : ℕ → Space) (k : ℕ) :
    walkPos (consSteps y ω) (k + 1) = y + walkPos ω k := by
  unfold walkPos
  rw [Finset.sum_range_succ']
  simp [consSteps, add_comm]

theorem measurable_consSteps : Measurable fun p : Space × (ℕ → Space) => consSteps p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold consSteps
  split_ifs
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem lintegral_heatLaw {t : ℝ} {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂heatLaw t = ∫⁻ y, ENNReal.ofReal (heat t y) * f y := by
  unfold heatLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (Sausage.measurable_ofReal_heat t) hf]
  rfl

theorem lintegral_consSteps {F : (ℕ → Space) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂freeWalk h =
      ∫⁻ y, ENNReal.ofReal (heat h y) * ∫⁻ ω, F (consSteps y ω) ∂freeWalk h := by
  have hm : Measurable fun y : Space => ∫⁻ ω, F (consSteps y ω) ∂freeWalk h :=
    (hF.comp measurable_consSteps).lintegral_prod_right'
  have h0 : (freeWalk h).map (fun ω => ω 0) = heatLaw h :=
    Measure.infinitePi_map_eval (fun _ : ℕ => heatLaw h) 0
  rw [lintegral_splice 1 hF, ← lintegral_heatLaw hm, ← h0,
    lintegral_map hm (measurable_pi_apply 0)]
  simp_rw [spliceSteps_one]

/-! ### The arm as a walk -/

theorem measurable_walkPos (k : ℕ) : Measurable fun ω => walkPos ω k := Sausage.measurable_walkPos k

theorem measurable_walkPath (j : ℕ) : Measurable fun p : Space × (ℕ → Space) =>
    (fun k : Fin (j + 1) => p.1 + walkPos p.2 k) :=
  measurable_pi_iff.2 fun k => measurable_fst.add ((measurable_walkPos _).comp measurable_snd)

theorem walkPath_consSteps (a y : Space) (ω : ℕ → Space) (j : ℕ) :
    (fun k : Fin (j + 1 + 1) => a + walkPos (consSteps y ω) k) =
      Fin.cons a fun k : Fin (j + 1) => y + a + walkPos ω k := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [walkPos]
  · simp only [Fin.val_succ, Fin.cons_succ, walkPos_consSteps]
    abel

/-- **The integral over the arms from `a` to `z`** as a mean over the free walk. -/
theorem armIntegral_eq_lintegral (z : Space) : ∀ (j : ℕ) (a : Space)
    {f : (Fin (j + 1) → Space) → ℝ≥0∞}, Measurable f → armIntegral h a z f =
      ∫⁻ ω, ENNReal.ofReal (heat h (z - (a + walkPos ω j))) * f (fun k => a + walkPos ω k)
        ∂freeWalk h
  | 0, a, f, hf => by
    unfold armIntegral
    have h1 : ∀ ω : ℕ → Space, (fun k : Fin (0 + 1) => a + walkPos ω k) = fun _ => a := by
      intro ω
      funext k
      have : (k : ℕ) = 0 := by omega
      simp [this, walkPos]
    have h2 : ∀ Q : Fin 0 → Space, (Fin.cons a Q : Fin (0 + 1) → Space) = fun _ => a := by
      intro Q
      funext k
      obtain rfl : k = 0 := Fin.ext (by omega)
      simp
    rw [Unfold.lintegral_startLegs a 0 (by fun_prop), volume_pi,
      Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]
    simp_rw [h1, h2]
    simp [walkPos, Unfold.legKernel_split]
  | j + 1, a, f, hf => by
    have hfm : Measurable fun p : Space × (Fin (j + 1) → Space) =>
        f (Fin.cons a (Fin.cons p.1 (Fin.tail p.2) : Fin (j + 1) → Space)) := by
      refine hf.comp (Unfold.measurable_cons measurable_const
        (Unfold.measurable_cons measurable_fst ?_))
      exact measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
    have hf' : Measurable fun w : Fin (j + 1) → Space => f (Fin.cons a w) := by fun_prop
    have hR : Measurable fun ω : ℕ → Space =>
        ENNReal.ofReal (heat h (z - (a + walkPos ω (j + 1)))) * f (fun k => a + walkPos ω k) := by
      refine Measurable.mul ?_ (hf.comp ((measurable_walkPath (j + 1)).comp
        (measurable_const.prodMk measurable_id)))
      have := measurable_walkPos (j + 1)
      fun_prop
    rw [lintegral_consSteps hR]
    unfold armIntegral
    rw [Unfold.lintegral_startLegs a (j + 1) (by fun_prop), volume_pi,
      Unfold.lintegral_pi_cons _ (by fun_prop), ← lintegral_add_right_eq_self _ a]
    refine lintegral_congr fun y => ?_
    have hih := armIntegral_eq_lintegral z j (y + a) hf'
    unfold armIntegral at hih
    rw [Unfold.lintegral_startLegs (y + a) j (by fun_prop)] at hih
    have hL : ∀ Q : Fin j → Space, legKernel (heat h) (Fin.cons a (Fin.cons (y + a) Q :
        Fin (j + 1) → Space) : Fin (j + 1 + 1) → Space) (fun _ => z) *
          f (Fin.cons a (Fin.cons (y + a) Q : Fin (j + 1) → Space)) =
        ENNReal.ofReal (heat h y) * (legKernel (heat h) (Fin.cons (y + a) Q : Fin (j + 1) → Space)
          (fun _ => z) * f (Fin.cons a (Fin.cons (y + a) Q : Fin (j + 1) → Space))) := by
      intro Q
      rw [Unfold.legKernel_cons (heat h) a _ _ (fun _ => z) rfl, mul_assoc]
      simp
    simp_rw [hL]
    rw [lintegral_const_mul _ (by fun_prop), ← volume_pi, hih]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [walkPath_consSteps, walkPos_consSteps]
    congr 4
    abel

/-- The mean of the last heat kernel. -/
theorem lintegral_heat_walkPos (n : ℕ) (x : Space) :
    ∫⁻ ω, ENNReal.ofReal (heat h (x - walkPos ω n)) ∂freeWalk h =
      ENNReal.ofReal (heat ((n + 1) * h) x) := by
  have hpos := hh.out
  cases n with
  | zero => simp [walkPos]
  | succ n =>
    have hmap := Sausage.map_walkPos_heat (heatLaw h) rfl hpos n
    have hm : Measurable fun y : Space => ENNReal.ofReal (heat h (x - y)) := by fun_prop
    have h1 := lintegral_map (μ := walkLaw (heatLaw h)) hm (measurable_walkPos (n + 1))
    unfold freeWalk
    rw [← h1, hmap, lintegral_heatLaw hm]
    have h2 := Unfold.lintegral_heat_mul_heat (s := ((n + 1 : ℕ) : ℝ) * h) (t := h)
      (by positivity) hpos 0 x
    simp only [sub_zero] at h2
    rw [h2]
    congr 2
    push_cast
    ring

/-! ### Events for the first steps -/

/-- The event `A` depends on the first `p` steps only. -/
def DependsOnFirst (p : ℕ) (A : Set (ℕ → Space)) : Prop :=
  ∀ ω ω' : ℕ → Space, (∀ i < p, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

theorem DependsOnFirst.mono {p q : ℕ} {A : Set (ℕ → Space)} (hA : DependsOnFirst p A) (hpq : p ≤ q) :
    DependsOnFirst q A := fun ω ω' h => hA ω ω' fun i hi => h i (hi.trans_le hpq)

theorem DependsOnFirst.splice {p : ℕ} {A : Set (ℕ → Space)} (hA : DependsOnFirst p A)
    (ω ω' : ℕ → Space) : spliceSteps p (ω, ω') ∈ A ↔ ω ∈ A :=
  hA _ _ fun i hi => by simp [spliceSteps, hi]

theorem DependsOnFirst.shift {p : ℕ} {A : Set (ℕ → Space)} (hA : DependsOnFirst p A) (s : ℕ) :
    DependsOnFirst (s + p) (shiftSteps s ⁻¹' A) := fun ω ω' h =>
  hA _ _ fun i hi => h (s + i) (by omega)

/-- A shift does not change the law of the steps. -/
theorem freeWalk_preimage_shift (s : ℕ) {A : Set (ℕ → Space)} (hA : MeasurableSet A) :
    freeWalk h (shiftSteps s ⁻¹' A) = freeWalk h A := by
  have h1 := Sausage.lintegral_mul_shiftSteps (heatLaw h) s (F := fun _ => 1) (G := A.indicator 1)
    measurable_const (measurable_one.indicator hA) fun _ => rfl
  simp only [one_mul, lintegral_const, measure_univ] at h1
  rw [lintegral_indicator_one hA] at h1
  unfold freeWalk
  rw [← h1, ← lintegral_indicator_one (hA.preimage (Sausage.measurable_shiftSteps s))]
  rfl

theorem heat_le_inv {t : ℝ} (ht : 0 < t) (x : Space) : heat t x ≤ (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := by
  have hpi := Real.pi_pos
  unfold heat
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  have : 0 ≤ ‖x‖ ^ 2 / (4 * t) := by positivity
  linarith

/-- An event for the first `p` steps, with the supremum of the heat kernel for the other steps. -/
theorem lintegral_indicator_heat_le {p n : ℕ} {A : Set (ℕ → Space)} (hA : MeasurableSet A)
    (hd : DependsOnFirst p A) (x : Space) :
    ∫⁻ ω, ENNReal.ofReal (heat h (x - walkPos ω (p + n))) * A.indicator 1 ω ∂freeWalk h ≤
      ENNReal.ofReal ((4 * Real.pi * ((n + 1) * h)) ^ (-(3 / 2 : ℝ))) * freeWalk h A := by
  have hpos := hh.out
  have hi : Measurable (A.indicator (1 : (ℕ → Space) → ℝ≥0∞)) := measurable_one.indicator hA
  have hw := measurable_walkPos (p + n)
  have hwn := measurable_walkPos n
  rw [lintegral_splice p (by fun_prop)]
  calc ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (heat h (x - walkPos (spliceSteps p (ω, ω')) (p + n))) *
        A.indicator 1 (spliceSteps p (ω, ω')) ∂freeWalk h ∂freeWalk h
      = ∫⁻ ω, ENNReal.ofReal (heat ((n + 1) * h) (x - walkPos ω p)) * A.indicator 1 ω
          ∂freeWalk h := by
        refine lintegral_congr fun ω => ?_
        have h1 : ∀ ω', A.indicator (1 : (ℕ → Space) → ℝ≥0∞) (spliceSteps p (ω, ω')) =
            A.indicator 1 ω := by
          intro ω'
          by_cases hω : ω ∈ A
          · rw [indicator_of_mem hω, indicator_of_mem ((hd.splice ω ω').2 hω)]
            rfl
          · rw [indicator_of_notMem hω, indicator_of_notMem fun h' => hω ((hd.splice ω ω').1 h')]
        have h2 : ∀ ω', x - walkPos (spliceSteps p (ω, ω')) (p + n) =
            x - walkPos ω p - walkPos ω' n := by
          intro ω'
          rw [Sausage.walkPos_add, Sausage.walkPos_spliceSteps le_rfl,
            Sausage.shiftSteps_spliceSteps, sub_sub]
        simp_rw [h1, h2]
        rw [lintegral_mul_const _ (by fun_prop), lintegral_heat_walkPos]
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((4 * Real.pi * ((n + 1) * h)) ^ (-(3 / 2 : ℝ))) * A.indicator 1 ω ∂freeWalk h := by
        refine lintegral_mono fun ω => ?_
        gcongr
        exact heat_le_inv (by positivity) _
    _ = _ := by rw [lintegral_const_mul _ hi, lintegral_indicator_one hA]

/-- Widening a three-dimensional Gaussian costs at most four. -/
theorem heat_wider {t : ℝ} (ht : 0 < t) (z : Space) :
    heat t z * Real.exp (‖z‖ ^ 2 / (8 * t)) ≤ 4 * heat (2 * t) z := by
  have hpi := Real.pi_pos
  have h : -‖z‖ ^ 2 / (4 * t) + ‖z‖ ^ 2 / (8 * t) = -‖z‖ ^ 2 / (4 * (2 * t)) := by
    field_simp
    ring
  unfold heat
  rw [mul_assoc, ← Real.exp_add, h, ← mul_assoc 4 ( _ ^ (_ : ℝ)),
    show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← mul_assoc (4:ℝ)]
  have h2 : 1 ≤ (4 : ℝ) * (2:ℝ) ^ (-(3/2:ℝ)) := by
    have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (-2:ℝ) ≤ -(3/2:ℝ))
    norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at he ⊢
    linarith
  rw [← mul_assoc 4 ((2:ℝ)^(-(3/2:ℝ)))]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity : 0 ≤ (4 * Real.pi * t) ^ (-(3/2:ℝ))) h2) (by positivity)

/-- The geometric mean of the supremum and of the heat kernel. -/
theorem heat_geometric_mean {t σ θ : ℝ} (ht : 0 < t) (hσ : t / 4 ≤ σ) (hθ : 0 ≤ θ) (x : Space) :
    (4 * Real.pi * σ) ^ (-(3 / 2 : ℝ)) * θ ^ 2 * heat t x ≤ (8 * θ * heat (2 * t) x) ^ 2 := by
  have hpi := Real.pi_pos
  have h1 : (4 * Real.pi * σ) ^ (-(3 / 2 : ℝ)) ≤
      8 * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := by
    have eq : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      norm_num
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 4 * Real.pi * (t/4))
      (mul_le_mul_of_nonneg_left hσ (by positivity)) (by norm_num : -(3/2:ℝ) ≤ 0)).trans_eq ?_
    rw [show 4 * Real.pi * (t/4) = (4:ℝ)⁻¹ * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), eq, inv_inv]
  have h3 : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * heat t x = 8 * heat (2 * t) x ^ 2 := by
    have h2 : ((2:ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 1 / 8 := by
      rw [← Real.rpow_mul_natCast (by norm_num), show -(3/2:ℝ) * ↑(2:ℕ) = -3 by norm_num]
      norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    unfold heat
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), mul_pow _ (Real.exp _) _, mul_pow, h2, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (-‖x‖ ^ 2 / (4 * (2 * t))) = -‖x‖ ^ 2 / (4 * t) := by
      push_cast; field_simp
    rw [this]
    ring
  calc _ ≤ 8 * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * θ ^ 2 * heat t x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
            (Unfold.heat_nonneg ht _)
    _ = 8 * θ ^ 2 * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * heat t x) := by ring
    _ = (8 * θ * heat (2 * t) x) ^ 2 := by rw [h3]; ring

/-- **Events for the first three quarters of the time.** -/
theorem armIntegral_le_of_first {j p : ℕ} (hp : 4 * p ≤ 3 * (j + 1)) {θ : ℝ} (hθ : 0 ≤ θ)
    {A : Set (ℕ → Space)} (hA : MeasurableSet A) (hd : DependsOnFirst p A)
    (hPA : freeWalk h A ≤ ENNReal.ofReal (θ ^ 2)) (a z : Space)
    {f : (Fin (j + 1) → Space) → ℝ≥0∞} (hf : Measurable f)
    (hfA : ∀ ω, f (fun k => a + walkPos ω k) ≤ A.indicator 1 ω) :
    armIntegral h a z f ≤ ENNReal.ofReal (8 * θ * heat (2 * ((j + 1) * h)) (z - a)) := by
  have hpos := hh.out
  obtain ⟨n, rfl⟩ : ∃ n, j = p + n := ⟨j - p, by omega⟩
  have hi : Measurable (A.indicator (1 : (ℕ → Space) → ℝ≥0∞)) := measurable_one.indicator hA
  have hw := measurable_walkPos (p + n)
  have h0 : armIntegral h a z f ≤
      ∫⁻ ω, ENNReal.ofReal (heat h (z - a - walkPos ω (p + n))) * A.indicator 1 ω ∂freeWalk h := by
    rw [armIntegral_eq_lintegral z (p + n) a hf]
    refine lintegral_mono fun ω => ?_
    simp only [sub_sub]
    gcongr
    exact hfA ω
  have h1 : armIntegral h a z f ≤
      ENNReal.ofReal ((4 * Real.pi * ((n + 1) * h)) ^ (-(3 / 2 : ℝ)) * θ ^ 2) := by
    refine h0.trans ((lintegral_indicator_heat_le hA hd _).trans ?_)
    rw [ENNReal.ofReal_mul (by have := Real.pi_pos; positivity)]
    gcongr
  have h2 : armIntegral h a z f ≤ ENNReal.ofReal (heat (((p + n : ℕ) + 1) * h) (z - a)) := by
    refine h0.trans ?_
    rw [← lintegral_heat_walkPos (h := h) (p + n) (z - a)]
    refine lintegral_mono fun ω => ?_
    refine mul_le_of_le_one_right' ?_
    exact indicator_le_self' (fun _ _ => zero_le) ω
  have hn : (((p + n : ℕ) : ℝ) + 1) * h / 4 ≤ (n + 1) * h := by
    have h3 : (((p + n : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) := by
      have : p + n + 1 ≤ 4 * (n + 1) := by omega
      exact_mod_cast this
    nlinarith
  have h3 := heat_geometric_mean (t := ((p + n : ℕ) + 1) * h) (by positivity) hn hθ (z - a)
  set X := (4 * Real.pi * ((n + 1) * h)) ^ (-(3 / 2 : ℝ)) * θ ^ 2
  set Y := heat (((p + n : ℕ) + 1) * h) (z - a)
  set Z := 8 * θ * heat (2 * (((p + n : ℕ) + 1) * h)) (z - a) with hZ
  have hZ0 : 0 ≤ Z := by
    have := Sausage.heat_pos (s := 2 * (((p + n : ℕ) + 1) * h)) (by positivity) (z - a)
    positivity
  rcases le_or_gt X Z with hX | hX
  · exact h1.trans (ENNReal.ofReal_le_ofReal hX)
  · refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    by_contra hY
    push Not at hY
    nlinarith

/-! ### Reversal of the time -/

omit hh in
theorem legKernel_withEnd {j : ℕ} (w : Fin (j + 1) → Space) (z : Space) :
    legKernel (heat h) w (fun _ => z) = ∏ k : Fin (j + 1),
      ENNReal.ofReal (heat h (withEnd w z k.succ - withEnd w z k.castSucc)) := by
  rw [Unfold.legKernel_split, Fin.prod_univ_castSucc]
  unfold withEnd
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

@[fun_prop]
theorem measurable_withEnd {γ : Type*} [MeasurableSpace γ] {j : ℕ} {f : γ → Fin (j + 1) → Space}
    {g : γ → Space} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => withEnd (f c) (g c) := by
  unfold withEnd
  exact Unfold.measurable_snoc hg hf

theorem withEnd_rev {j : ℕ} (a z : Space) (Q : Fin j → Space) :
    withEnd (Fin.cons a fun i => Q i.rev : Fin (j + 1) → Space) z =
      fun k => withEnd (Fin.cons z Q : Fin (j + 1) → Space) a k.rev := by
  unfold withEnd
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Fin.snoc_last, Fin.rev_last]
    exact (Fin.snoc_castSucc (α := fun _ => Space) a (Fin.cons z Q) 0).symm
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Fin.cons_zero, Fin.castSucc_zero, Fin.rev_zero, Fin.snoc_last]
    · rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.rev_succ, Fin.snoc_castSucc, Fin.rev_castSucc,
        Fin.cons_succ]

/-- The weight of the steps does not change under reversal of the time. -/
theorem armIntegral_rev {j : ℕ} (a z : Space) {F : (Fin (j + 2) → Space) → ℝ≥0∞}
    (hF : Measurable F) :
    armIntegral h a z (fun w : Fin (j + 1) → Space => F (withEnd w z)) =
      armIntegral h z a fun w : Fin (j + 1) → Space => F fun k => withEnd w a k.rev := by
  have hF' : Measurable fun w : Fin (j + 2) → Space => F fun k => w k.rev :=
    hF.comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have hm : Measurable fun w : Fin (j + 1) → Space => F fun k => withEnd w a k.rev :=
    hF'.comp (measurable_withEnd measurable_id measurable_const)
  unfold armIntegral
  rw [Unfold.lintegral_startLegs a j (by fun_prop), Unfold.lintegral_startLegs z j (by fun_prop),
    volume_pi, ← BoseGas2D.Gas.LoopBounds.lintegral_pi_comp_equiv (ν := (volume : Measure Space)) Fin.revPerm]
  refine lintegral_congr fun Q => ?_
  simp only [Fin.revPerm_apply]
  rw [withEnd_rev, legKernel_withEnd, legKernel_withEnd, withEnd_rev]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  rw [Unfold.heat_sub_comm]

/-- **Events for the last three quarters of the time.** -/
theorem armIntegral_le_of_last {j p : ℕ} (hp : 4 * p ≤ 3 * (j + 1)) {θ : ℝ} (hθ : 0 ≤ θ)
    {A : Set (ℕ → Space)} (hA : MeasurableSet A) (hd : DependsOnFirst p A)
    (hPA : freeWalk h A ≤ ENNReal.ofReal (θ ^ 2)) (a z : Space)
    {F : (Fin (j + 2) → Space) → ℝ≥0∞} (hF : Measurable F)
    (hFA : ∀ ω, F (fun k => withEnd (fun k : Fin (j + 1) => z + walkPos ω k) a k.rev) ≤
      A.indicator 1 ω) :
    armIntegral h a z (fun w : Fin (j + 1) → Space => F (withEnd w z)) ≤
      ENNReal.ofReal (8 * θ * heat (2 * ((j + 1) * h)) (z - a)) := by
  have hF' : Measurable fun w : Fin (j + 2) → Space => F fun k => w k.rev :=
    hF.comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have hm : Measurable fun w : Fin (j + 1) → Space => F fun k => withEnd w a k.rev :=
    hF'.comp (measurable_withEnd measurable_id measurable_const)
  rw [armIntegral_rev a z hF, Unfold.heat_sub_comm]
  exact armIntegral_le_of_first hp hθ hA hd hPA z a hm hFA

end Bulk.FreePaths
