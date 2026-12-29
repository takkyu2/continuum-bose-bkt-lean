module

public import Bulk.HalfLoss
public import Bulk.UnfoldLegs

/-! # One extra point in the same cell

Exchanging the extra point with any label in that cell preserves the full product
law, without a normalization or an assumption of positive cell volume.
-/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal

namespace Bulk.Half
variable {S : Type} [MeasurableSpace S] {n : ℕ}

lemma int_relabel (μ : Fin n → Measure S) [∀ i, SigmaFinite (μ i)] (σ : Perm (Fin n))
    (hs : ∀ i, μ (σ i) = μ i) {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (X ∘ σ) ∂Measure.pi μ = ∫⁻ X, f X ∂Measure.pi μ := by
  have h := (measurePreserving_piCongrLeft (α := fun _ : Fin n => S) μ σ.symm).lintegral_comp hf
  change (∫⁻ X, _ ∂Measure.pi (fun i => μ (σ.symm i))) = _ at h
  have ht' : (fun i => μ (σ.symm i)) = μ := by
    funext i
    simpa using (hs (σ.symm i)).symm
  rw [ht'] at h
  rw [← h]
  refine lintegral_congr fun X => congrArg f ?_
  funext i
  have ha := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => S) σ.symm X (σ i)
  rw [symm_apply_apply] at ha
  exact ha.symm

def slice (ν : Measure S) (s : Fin n → Set S) :=
  Measure.pi (fun i => ν.restrict (s i))

lemma in_slice (ν : Measure S) [IsFiniteMeasure ν] {s : Fin n → Set S}
    (hs : ∀ i, MeasurableSet (s i)) :
    ∀ᵐ X ∂slice ν s, ∀ i, X i ∈ s i := by
  unfold slice
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hs)] with X h
  exact fun i => h i (Set.mem_univ _)

def drop (W : Fin (n+1) → S) : Fin n → S := W ∘ Fin.succ

def move (i : Fin n) (W : Fin (n+1) → S) := W ∘ swap 0 i.succ

@[fun_prop] lemma measurable_drop : Measurable (drop (S:=S) (n:=n)) := by
  unfold drop
  fun_prop

@[fun_prop] lemma measurable_move (i : Fin n) : Measurable (move (S:=S) i) := by
  unfold move
  fun_prop

omit [MeasurableSpace S] in
lemma move_three {i j : Fin n} (hne : i ≠ j) (W : Fin (n+1) → S) :
    drop (move i (move j (move i W))) = drop W ∘ swap i j := by
  funext k
  by_cases hi : k = i
  · simp [drop,move,hi,Ne.symm hne,swap_apply_of_ne_of_ne]
  by_cases hj : k = j
  · simp [drop,move,hj,Ne.symm hne,swap_apply_of_ne_of_ne]
  simp [drop,move,swap_apply_of_ne_of_ne,hi,hj]

lemma int_move (ν : Measure S) [IsFiniteMeasure ν] (s : Fin (n+1) → Set S)
    (i : Fin n) (hi : s 0 = s i.succ)
    {f : (Fin (n+1) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (move i X) ∂slice ν s = ∫⁻ X, f X ∂slice ν s := by
  refine int_relabel _ (swap 0 i.succ) (fun k => ?_) hf
  by_cases hk : k = 0
  · simp [hk,hi]
  by_cases hl : k = i.succ
  · simp [hl,hi]
  simp [swap_apply_of_ne_of_ne hk hl]

lemma int_drop (ν : Measure S) [IsFiniteMeasure ν] (s : Fin n → Set S)
    (a : Set S) {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (drop X) ∂slice ν (Fin.cons a s) =
      ν a * ∫⁻ X, f X ∂slice ν s := by
  unfold slice
  rw [Unfold.lintegral_pi_cons _ (f:=fun W => f (drop W)) (hf.comp measurable_drop)]
  simp [drop,Function.comp_def,lintegral_const,mul_comm]

lemma slice_zero (ν : Measure S) [IsFiniteMeasure ν] (s : Fin n → Set S)
    (i : Fin n) (hi : ν (s i) = 0) : slice ν s = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [slice,Measure.pi_univ]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Bulk.Half
