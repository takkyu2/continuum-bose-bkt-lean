module

public import BoseGas2D.Gas.Expansion

/-! # A pair system with arbitrary external activities -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Activity

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

structure Net (ι Ω : Type) [MeasurableSpace Ω] where
  μ : ι → Measure Ω
  unit : ∀ i, IsProbabilityMeasure (μ i)
  G : SimpleGraph ι
  d : Sym2 ι → (ι → Ω) → ℝ
  dm : ∀ e, Measurable (d e)
  dr : ∀ e x, 0 ≤ d e x ∧ d e x ≤ 1
  dep : ∀ e, DependsOn (d e) {i | i ∈ e}
  w : ι → Ω → ι → Ω → ℝ
  wm : ∀ i x j, Measurable (w i x j)
  wr : ∀ i x j y, 0 ≤ w i x j y ∧ w i x j y ≤ 1
  factor : ∀ i j x, w i (x i) j (x j) = if G.Adj i j then 1 - d s(i,j) x else 1

instance (M : Net ι Ω) (i : ι) : IsProbabilityMeasure (M.μ i) := M.unit i

structure Test (f : ι → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (f i)
  nn : ∀ i x, 0 ≤ f i x
  le : ∀ i x, f i x ≤ 1

variable (M : Net ι Ω) {f g : ι → Ω → ℝ} {U : Finset ι} {i : ι}

def Net.add (f : ι → Ω → ℝ) (i : ι) (x : Ω) := fun j y => f j y * M.w i x j y

lemma test_one : Test (1 : ι → Ω → ℝ) :=
  ⟨fun _ => measurable_const,fun _ _ => zero_le_one,fun _ _ => le_rfl⟩

lemma Test.add (hf : Test f) (i : ι) (x : Ω) : Test (M.add f i x) :=
  ⟨fun j => (hf.meas j).mul (M.wm i x j),
   fun j y => mul_nonneg (hf.nn _ _) (M.wr _ _ _ _).1,
   fun j y => mul_le_one₀ (hf.le _ _) (M.wr _ _ _ _).1 (M.wr _ _ _ _).2⟩

def Net.inside (S : Finset ι) := Expansion.inside M.G.edgeFinset S

def Net.density (f : ι → Ω → ℝ) (U : Finset ι) (x : ι → Ω) :=
  (∏ j ∈ U, f j (x j)) * ∏ e ∈ M.inside U, (1-M.d e x)

def Net.Z (f : ι → Ω → ℝ) (U : Finset ι) : ℝ := ∫ x, M.density f U x ∂Measure.pi M.μ

lemma Net.meas (hf : Test f) (U : Finset ι) : Measurable (M.density f U) :=
  (Finset.measurable_fun_prod U fun j _ => (hf.meas j).comp (measurable_pi_apply j)).mul
    (Finset.measurable_fun_prod _ fun e _ => measurable_const.sub (M.dm e))

lemma Net.integrable (hf : Test f) (U : Finset ι) :
    Integrable (M.density f U) (Measure.pi M.μ) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (M.meas hf U).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hn e := sub_nonneg.mpr (M.dr e x).2
  rw [Real.norm_of_nonneg (show 0 ≤ M.density f U x from
    mul_nonneg (Finset.prod_nonneg fun _ _ => hf.nn _ _)
      (Finset.prod_nonneg fun e _ => hn e))]
  have aux {α : Type} (A : Finset α) (f : α → ℝ) (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ 1) :
      ∏ i ∈ A, f i ≤ 1 := by
    simpa using Finset.prod_le_prod₀ (s := A) (fun i _ => h i) (fun i _ => h' i)
  exact mul_le_one₀ (aux U (fun i => f i (x i)) (fun _ => hf.nn _ _) (fun _ => hf.le _ _))
    (Finset.prod_nonneg fun e _ => hn e)
    (aux _ (fun e => 1-M.d e x) hn (fun e => sub_le_self _ (M.dr e x).1))

lemma Net.congr (he : ∀ i ∈ U, f i = g i) : M.Z f U = M.Z g U := by
  unfold Z density
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (· * _)
    (Finset.prod_congr rfl fun j hj => by rw [he j hj]))

@[simp] lemma Net.empty (f : ι → Ω → ℝ) : M.Z f ∅ = 1 := by
  have he : M.inside ∅ = ∅ := by
    ext e
    induction e with
    | _ i j =>
      simp [Net.inside,mem_inside,Sym2.mem_iff]
      exact fun _ => ⟨i,by simp⟩
  simp [Z,density,he]

end Bulk.Activity
