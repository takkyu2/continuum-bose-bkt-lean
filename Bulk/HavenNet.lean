module

public import Bulk.HavenPrice
public import Bulk.ArmExpansionTools

/-! # Networks of probability measures with symmetric nonnegative pair energies -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Haven
open MeasureTheory Finset Activity Classical
open scoped ENNReal
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {M : Net ι Ω} {q D ε : ℝ} {i j : ι}
open BoseGas2D.Gas BoseGas2D.Gas.Expansion

structure Energy (Ω : Type) [MeasurableSpace Ω] where
  f : Ω → Ω → ℝ
  symm : ∀ x y, f x y = f y x
  nn : ∀ x y, 0 ≤ f x y
  meas : Measurable (Function.uncurry f)

variable (E : Energy Ω) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (G : SimpleGraph ι)

def Energy.pair (w : ι → Ω) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j => E.f (w i) (w j),fun i j => E.symm _ _⟩

def Energy.gap (e : Sym2 ι) (w : ι → Ω) := 1 - Real.exp (-E.pair w e)

lemma Energy.gap_meas (e : Sym2 ι) : Measurable (E.gap e) := by
  induction e with
  | _ i j =>
    have hm : Measurable (fun w : ι → Ω => E.f (w i) (w j)) :=
      E.meas.comp (f:=fun w : ι → Ω => (w i,w j)) (by fun_prop)
    exact measurable_const.sub hm.neg.exp

lemma Energy.gap_range (e : Sym2 ι) (w : ι → Ω) : 0 ≤ E.gap e w ∧ E.gap e w ≤ 1 := by
  have h : 0 ≤ E.pair w e := by induction e with | _ i j => exact E.nn _ _
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)),sub_le_self _ (Real.exp_pos _).le⟩

lemma Energy.depends (e : Sym2 ι) : DependsOn (E.gap e) {u | u ∈ e} := by
  induction e with
  | _ i j =>
    intro w w' h
    change 1 - Real.exp (-E.f (w i) (w j)) = 1 - Real.exp (-E.f (w' i) (w' j))
    rw [h i (Sym2.mem_mk_left i j),h j (Sym2.mem_mk_right i j)]

def Energy.net : Net ι Ω where
  μ := μ
  unit := fun _ => inferInstance
  G := G
  d := E.gap
  dm := E.gap_meas
  dr := E.gap_range
  dep := E.depends
  w := fun i x j y => if G.Adj i j then Real.exp (-E.f x y) else 1
  wm := by
    intro i x j
    by_cases h : G.Adj i j
    · simp only [h,if_true]
      exact (E.meas.comp (measurable_const.prodMk measurable_id)).neg.exp
    simp only [h,if_false];exact measurable_const
  wr := by
    intro i x j y
    split
    · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (E.nn _ _))⟩
    exact ⟨zero_le_one,le_rfl⟩
  factor := by
    intro i j w
    simp [Energy.gap,Energy.pair]

lemma Energy.joint : Joint (E.net μ G) := by
  intro i j h
  change G.Adj i j at h
  simp only [net,h,if_true]
  exact E.meas.neg.exp

end Bulk.Haven
