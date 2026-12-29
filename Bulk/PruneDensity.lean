module

public import Bulk.PruneModel
public import Bulk.PruneIntegral
public import Bulk.ArmExpansionTools

/-! # Identifying the partition function with the unnormalized integral on active rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Prune

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [DecidableEq ι]

open Classical Choice

def active (I : Finset ι) (L r : ℝ) (f : ι → Space → ℝ≥0∞)
    (hb : ∀ i, ∫⁻ x, f i x ≤ 1) : Model ι where
  μ i := if i ∈ I then volume.withDensity (f i) else Measure.dirac 0
  bound i := by
    split
    · rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
      exact hb i
    · simp
  safe i x j := if i ∈ I ∧ j ∈ I then {y | r < torusNorm L (x - y)} else univ
  symm i x j y := by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [hi,hj,torusNorm_sub_comm L x y]
  meas i j := by
    split
    · exact measurableSet_lt measurable_const
        ((measurable_torusNorm L).comp (measurable_fst.sub measurable_snd))
    · simp

variable {L r : ℝ} {I U : Finset ι} {f : ι → Space → ℝ≥0∞} {hb : ∀ i, ∫⁻ x, f i x ≤ 1}
  {A : ι → Set Space}

lemma active_mu (i : ι) : (active I L r f hb).μ i =
    if i ∈ I then volume.withDensity (f i) else Measure.dirac 0 := rfl

lemma active_safe (i : ι) (x : Space) (j : ι) : (active I L r f hb).safe i x j =
    if i ∈ I ∧ j ∈ I then {y | r < torusNorm L (x - y)} else univ := rfl

lemma active_common {g : ι → Space → ℝ≥0∞} {hg : ∀ i, ∫⁻ x, g i x ≤ 1} :
    (active I L r f hb).safe = (active I L r g hg).safe := by
  funext i x j
  rw [active_safe,active_safe]

lemma active_restrict (hA : ∀ i, MeasurableSet (A i)) (hout : ∀ i ∉ I, A i = univ)
    (h : I ⊆ U) :
    (active I L r f hb).Z A U = (active I L r f hb).Z A I := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : U ⊆ I
    · rw [Finset.Subset.antisymm he h]
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp he
    let M := active I L r f hb
    have hs : I ⊆ U.erase i := Finset.subset_erase.mpr ⟨h,hn⟩
    have hu : M.μ i = Measure.dirac 0 := by simp [M,active,hn]
    have hr : M.restrict A i 0 = A := by ext; simp [M,Model.restrict,active,hn]
    have hh := M.step hA (Finset.notMem_erase i U)
    rw [Finset.insert_erase hi,hu, integral_dirac,Model.term,hout i hn,
      indicator_of_mem (mem_univ _),hr] at hh
    exact hh.trans (ih _ (Finset.erase_ssubset hi) hs)

lemma active_event (hb : ∀ i, ∫⁻ x, f i x ≤ 1) (L r : ℝ) (A : ι → Set Space)
    (I : Finset ι) (y : I → Space) :
    Function.updateFinset (0 : ι → Space) I y ∈ (active I L r f hb).event I A ↔
      (∀ i : I, y i ∈ A i) ∧ (∀ i j : I, i ≠ j → r < torusNorm L (y i - y j)) := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro i;simpa [Function.updateFinset_def,i.property] using h1 i i.property
    · intro i j he
      simpa [active,Function.updateFinset_def,i.property,j.property] using
        h2 i i.property j j.property (fun h => he (Subtype.ext h))
  · rintro ⟨h1,h2⟩
    constructor
    · intro i hi;simpa [Function.updateFinset_def,hi] using h1 ⟨i,hi⟩
    · intro i hi j hj he
      simpa [active,Function.updateFinset_def,hi,hj] using
        h2 ⟨i,hi⟩ ⟨j,hj⟩ (fun h => he (congrArg Subtype.val h))

lemma active_raw (hb : ∀ i, ∫⁻ x, f i x ≤ 1) (hm : ∀ i, Measurable (f i)) (L r : ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hf : ∀ i ∈ I, ∀ x, f i x ≠ 0 → x ∈ A i) :
    (active I L r f hb).raw I A =
      ∫⁻ y, exclusionDensity L r (fun i : I => f i) y := by
  let M := active I L r f hb
  let F := fun y : I → Space =>
    (M.event I A).indicator (1 : (ι → Space) → ℝ≥0∞) (Function.updateFinset 0 I y)
  have hF : Measurable F := (measurable_one.indicator (M.meas_event I hA)).comp
    (show Measurable (fun y => Function.updateFinset (0 : ι → Space) I y) by fun_prop)
  have he : (fun i : I => M.μ i) = fun i : I => volume.withDensity (f i) := by
    funext i
    simp [M,active,i.property]
  have hπ := ArmExpansion.pi_withDensity (fun _ : I => (volume : Measure Space))
    (f := fun i : I => f i) (fun i => hm i) (fun i =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (hb i))
  have hp : Measurable fun y : I → Space => ∏ i : I, f i (y i) :=
    Finset.measurable_fun_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  change (∫⁻ y, F y ∂Measure.pi fun i : I => M.μ i) = _
  rw [he,hπ,lintegral_withDensity_eq_lintegral_mul _ hp hF,volume_pi]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply,exclusionDensity]
  by_cases h : ∀ i : I, y i ∈ A i
  · unfold F
    split
    · rename_i hx
      rw [indicator_of_mem ((active_event hb L r A I y).mpr ⟨h,hx⟩),Pi.one_apply,mul_one]
    · rename_i hx
      rw [indicator_of_notMem (fun z => hx ((active_event hb L r A I y).mp z).2),mul_zero]
  · have hz : ∏ i : I, f i (y i) = 0 := by
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (not_not.mp (mt (hf i i.property (y i)) hi))
    rw [hz,zero_mul,ite_self]

lemma active_integral [Fintype ι] (hb : ∀ i, ∫⁻ x, f i x ≤ 1) (hm : ∀ i, Measurable (f i)) (L r : ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hout : ∀ i ∉ I, A i = univ)
    (hf : ∀ i ∈ I, ∀ x, f i x ≠ 0 → x ∈ A i) :
    ENNReal.ofReal ((active I L r f hb).Z A .univ) =
      ∫⁻ y, exclusionDensity L r (fun i : I => f i) y := by
  rw [active_restrict hA hout (Finset.subset_univ _),Model.Z,
     ENNReal.ofReal_toReal (Model.finite _ _ _),active_raw hb hm _ _ hA hf]

end Bulk.Prune
