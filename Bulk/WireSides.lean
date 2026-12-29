module

public import Bulk.WireReverse
public import Bulk.WireFit

/-! # Incoming and outgoing edges have the same conditional potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {P R : Finset ι} {φ : V → ℝ}
  {w : Perm ι → ℝ} {f : Perm ι → ι → ℝ} {σ : Perm ι}

omit [Fintype ι] [DecidableEq ι] in
lemma CycleTest.rev (hf : CycleTest f) : CycleTest (fun π => f π⁻¹) := by
  refine ⟨fun π i => ?_,fun π i => hf.2 _ _⟩
  simpa [Perm.inv_def] using (hf.1 π⁻¹ (π i)).symm

lemma field_reverse (w : Perm ι → ℝ) (P R : Finset ι) (f : Perm ι → ι → ℝ) :
    field (backward w) P R (fun π => f π⁻¹) = field w P R f := by
  ext i
  unfold field
  have hh : slice (backward w) P R = backward (slice w P R) := by
    ext π
    rw [slice,law_inv,mass_inv]; rfl
  rw [hh]
  exact avg_backward _ (fun π => f π i)

lemma Fits.incoming (h : Fits v R (field w P R f) φ) (hf : CycleTest f)
    (hs : Fixed v w σ) (hn : ∀ π, 0 ≤ w π) (hm : 0 < mass w P R) :
    Fits (v ∘ σ) R (field w P R f) φ := by
  intro k
  have step (u : ι → V) :
      ∑ i ∈ R, k (u i) * (field w P R f i - φ (u i)) =
      avg (slice w P R) (fun π => ∑ i ∈ R, k (u i) * (f π i - φ (u i))) := by
    rw [avg_sum _ R (fun i π => k (u i) * (f π i - φ (u i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avg_left,avg_sub,(slice_unit hn hm).const]; rfl
  rw [step,← h k,step]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hw : slice w P R π = 0
  · simp [hw]
  obtain ⟨hπ,he⟩ := slice_support hw
  congr 1
  have hr : Stable π R := (active_eq_iff.mp he).2.1
  refine Finset.sum_bij' (fun i _ => π i) (fun i _ => π.symm i)
    (fun i hi => (hr i).mpr hi) (fun i hi => (hr _).mp (by simpa using hi))
    (fun i _ => π.symm_apply_apply i) (fun i _ => π.apply_symm_apply i) ?_
  intro i _
  simp only [Function.comp_apply,hf.1,hs π hπ]

theorem UniformAt.two_sides (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π)
    (hm : 0 < mass w P R) (hf : CycleTest f) (hs : Fixed v w σ) :
    ∃ φ : V → ℝ,
      (∑ i ∈ R, (field w P R f i - φ (v i))^2) ≤ P.card ∧
      (∑ i ∈ R, (field w P R f i - φ (v (σ i)))^2) ≤ P.card := by
  obtain ⟨φ,h⟩ := exists_fit v R (field w P R f)
  refine ⟨φ,hw.fit_bound hn hm hf h,?_⟩
  rw [← field_reverse w P R f]
  exact (hw.reverse hs).fit_bound (fun _ => hn _) (by simpa using hm) hf.rev
    (by rw [field_reverse]; exact h.incoming hf hs hn hm)

end Bulk.Wire
