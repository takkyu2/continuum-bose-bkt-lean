-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.ShortagePeriodic

/-! # Gradients, tame functions and one-particle orbitals -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Bulk.Shortage

/-- The squared gradient of a function of one position. -/
def gradP (f : Space → ℝ) (z : Space) : ℝ :=
  ∑ k : Fin 3, (fderiv ℝ f z (EuclideanSpace.single k 1)) ^ 2

theorem gradP_nonneg (f : Space → ℝ) (z : Space) : 0 ≤ gradP f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_gradP (f : Space → ℝ) : Measurable (gradP f) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_fderiv_apply_const ℝ f _).pow_const 2

/-! ### Bounded Lipschitz functions -/

/-- Bounded Lipschitz functions. -/
def IsTame {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : Prop :=
  (∃ C, LipschitzWith C f) ∧ ∃ M, ∀ x, |f x| ≤ M

section Tame

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E'] {f g : E → ℝ}

theorem IsTame.mul (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x * g x := by
  obtain ⟨⟨Cf, hCf⟩, Mf, hMf⟩ := hf
  obtain ⟨⟨Cg, hCg⟩, Mg, hMg⟩ := hg
  refine ⟨⟨_, LipschitzWith.of_dist_le' (K := Mf * Cg + Mg * Cf) fun x y => ?_⟩, Mf * Mg,
    fun x => ?_⟩
  · have h1 := hCf.dist_le_mul x y
    have h2 := hCg.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    have h3 : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    have hMf0 := (abs_nonneg _).trans (hMf x)
    have hMg0 := (abs_nonneg _).trans (hMg x)
    exact add_le_add (mul_le_mul (hMf x) h2 (abs_nonneg _) hMf0)
      (mul_le_mul (hMg y) h1 (abs_nonneg _) hMg0)
  · rw [abs_mul]
    exact mul_le_mul (hMf x) (hMg x) (abs_nonneg _) ((abs_nonneg _).trans (hMf x))

theorem IsTame.add (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x + g x := by
  obtain ⟨⟨Cf, hCf⟩, Mf, hMf⟩ := hf
  obtain ⟨⟨Cg, hCg⟩, Mg, hMg⟩ := hg
  exact ⟨⟨_, hCf.add hCg⟩, Mf + Mg, fun x => (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

theorem isTame_const (c : ℝ) : IsTame fun _ : E => c :=
  ⟨⟨0, LipschitzWith.const c⟩, |c|, fun _ => le_rfl⟩

theorem IsTame.comp (hf : IsTame f) {h : E' → E} (hh : ∃ C, LipschitzWith C h) :
    IsTame fun x => f (h x) := by
  obtain ⟨⟨Cf, hCf⟩, Mf, hMf⟩ := hf
  obtain ⟨C, hC⟩ := hh
  exact ⟨⟨_, hCf.comp hC⟩, Mf, fun x => hMf _⟩

theorem isTame_sum {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsTame (f a)) :
    IsTame fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTame_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem isTame_prod {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsTame (f a)) :
    IsTame fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTame_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem IsTame.continuous (hf : IsTame f) : Continuous f := by
  obtain ⟨⟨C, hC⟩, -⟩ := hf
  exact hC.continuous

end Tame

theorem IsTame.exists_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : IsTame f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, |fderiv ℝ f x v| ≤ C * ‖v‖ := by
  obtain ⟨⟨C, hC⟩, -⟩ := hf
  refine ⟨C, C.2, fun x v => ?_⟩
  exact ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))

/-! ### The first position and the others -/

section Cons

variable {n : ℕ}

theorem cons_add_smul (z : Space) (X w : Fin n → Space) (s : ℝ) :
    (Fin.cons z (X + s • w) : Fin (n + 1) → Space) =
      Fin.cons z X + s • (Fin.cons 0 w : Fin (n + 1) → Space) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem norm_cons_zero_le (w : Fin n → Space) :
    ‖(Fin.cons 0 w : Fin (n + 1) → Space)‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simpa using norm_le_pi_norm w i

theorem single_zero_eq_cons (x : Space) :
    (Pi.single 0 x : Fin (n + 1) → Space) = Fin.cons x 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem single_succ_eq_cons (i : Fin n) (x : Space) :
    (Pi.single i.succ x : Fin (n + 1) → Space) = Fin.cons 0 (Pi.single i x) := by
  funext i'
  refine Fin.cases ?_ (fun i' => ?_) i'
  · simp
  · simp [Pi.single_apply]

/-- The gradient in the first position and in the others. -/
theorem gradSq_cons (f : (Fin (n + 1) → Space) → ℝ) (Y : Fin (n + 1) → Space) :
    gradSq f Y =
      ∑ k : Fin 3, (fderiv ℝ f Y (Fin.cons (EuclideanSpace.single k 1) 0)) ^ 2 +
      ∑ i : Fin n, ∑ k : Fin 3,
        (fderiv ℝ f Y (Fin.cons 0 (Pi.single i (EuclideanSpace.single k 1)))) ^ 2 := by
  rw [gradSq, Fin.sum_univ_succ]
  simp_rw [single_zero_eq_cons, single_succ_eq_cons]

theorem lipschitz_tail : LipschitzWith 1 (Fin.tail : (Fin (n + 1) → Space) → Fin n → Space) := by
  refine LipschitzWith.of_dist_le_mul fun Y Y' => ?_
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist Y Y' i.succ

theorem lipschitz_head : LipschitzWith 1 fun Y : Fin (n + 1) → Space => Y 0 := by
  refine LipschitzWith.of_dist_le_mul fun Y Y' => ?_
  rw [NNReal.coe_one, one_mul]
  exact dist_le_pi_dist Y Y' 0

/-- The projection to the other positions as a linear map. -/
def tailL (n : ℕ) : (Fin (n + 1) → Space) →L[ℝ] (Fin n → Space) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem tailL_apply (Y : Fin (n + 1) → Space) : tailL n Y = Fin.tail Y := rfl

/-- The displacement of the first particle from another one as a linear map. -/
def diffL (i : Fin n) : (Fin (n + 1) → Space) →L[ℝ] Space :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Space) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Space) i.succ

end Cons

theorem measurable_gradSq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Space) → ℝ) :
    Measurable (gradSq f) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_fderiv_apply_const ℝ f _).pow_const 2

theorem gradSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Space) → ℝ)
    (X : ι → Space) : 0 ≤ gradSq f X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Bounded measurable functions -/

/-- Bounded measurable functions. -/
def IsBdd {E : Type*} [MeasurableSpace E] (f : E → ℝ) : Prop :=
  Measurable f ∧ ∃ M, ∀ x, |f x| ≤ M

section Bdd

variable {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {f g : E → ℝ}

theorem IsBdd.add (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x + g x := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  obtain ⟨hg, Mg, hMg⟩ := hg
  exact ⟨hf.add hg, Mf + Mg, fun x => (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

theorem IsBdd.mul (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x * g x := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  obtain ⟨hg, Mg, hMg⟩ := hg
  refine ⟨hf.mul hg, Mf * Mg, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hMf x) (hMg x) (abs_nonneg _) ((abs_nonneg _).trans (hMf x))

theorem isBdd_const (c : ℝ) : IsBdd fun _ : E => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem IsBdd.sq (hf : IsBdd f) : IsBdd fun x => f x ^ 2 := by
  simp_rw [pow_two]
  exact hf.mul hf

theorem IsBdd.comp (hf : IsBdd f) {h : E' → E} (hh : Measurable h) : IsBdd fun x => f (h x) := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  exact ⟨hf.comp hh, Mf, fun x => hMf _⟩

theorem isBdd_sum {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsBdd (f a)) :
    IsBdd fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBdd_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem IsBdd.integrable (hf : IsBdd f) (μ : Measure E) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf, M, hM⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)

end Bdd

theorem IsTame.isBdd {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : E → ℝ} (hf : IsTame f) : IsBdd f := ⟨hf.continuous.measurable, hf.2⟩

theorem IsTame.isBdd_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsTame f) (v : E) :
    IsBdd fun x => fderiv ℝ f x v := by
  obtain ⟨C, -, hC⟩ := hf.exists_fderiv_le
  exact ⟨measurable_fderiv_apply_const ℝ f v, C * ‖v‖, fun x => hC x v⟩

theorem IsTame.isBdd_gradSq {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Space) → ℝ}
    (hf : IsTame f) : IsBdd (gradSq f) :=
  isBdd_sum _ fun _ _ => isBdd_sum _ fun _ _ => (hf.isBdd_fderiv _).sq

theorem IsTame.isBdd_gradP {f : Space → ℝ} (hf : IsTame f) : IsBdd (gradP f) :=
  isBdd_sum _ fun _ _ => (hf.isBdd_fderiv _).sq

theorem IsBdd.integrableOn_cells {L : ℝ} (hL : 0 < L) {ι : Type*} [Fintype ι]
    {f : (ι → Space) → ℝ} (hf : IsBdd f) : IntegrableOn f (cells ι L) := by
  have h : cells ι L = univ.pi fun _ => cell L := by ext; simp [cells]
  have : IsFiniteMeasure ((volume : Measure (ι → Space)).restrict (cells ι L)) :=
    isFiniteMeasure_restrict.2 (by
      rw [h, volume_pi_pi]
      simp only [Unfold.volume_cell hL, Finset.prod_const]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  exact hf.integrable _

theorem IsBdd.integrableOn_cell {L : ℝ} (hL : 0 < L) {f : Space → ℝ} (hf : IsBdd f) :
    IntegrableOn f (cell L) := by
  have := isFiniteMeasure_cell hL
  exact hf.integrable _

theorem measurable_cons_left {n : ℕ} (X : Fin n → Space) :
    Measurable fun z : Space => (Fin.cons z X : Fin (n + 1) → Space) :=
  Unfold.measurable_cons measurable_id measurable_const

theorem IsBdd.cons_left {n : ℕ} {f : (Fin (n + 1) → Space) → ℝ} (hf : IsBdd f) (X : Fin n → Space) :
    IsBdd fun z => f (Fin.cons z X) := hf.comp (measurable_cons_left X)

/-- An orbital with the maximal density `M` and the kinetic energy `e`. -/
structure IsOrbital (L : ℝ) (f : Space → ℝ) (M e : ℝ) : Prop where
  tame : IsTame f
  differentiable : Differentiable ℝ f
  period : ∀ w u, f (w + period L u) = f w
  sq_le : ∀ w, f w ^ 2 ≤ M
  norm : ∫ z in cell L, f z ^ 2 = 1
  energy : ∫ z in cell L, gradP f z ≤ e

end Bulk.Shortage
