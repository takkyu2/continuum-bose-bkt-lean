module

public import Bulk.WireFrame
public import Bulk.WireUnique

/-! # Closedness and minimization over the finite simplex -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Set

variable {V : Type*} {v : ι → V} {u w : Perm ι → ℝ} {σ : Perm ι} {P T : Finset ι}

lemma avg_gap (u : Perm ι → ℝ) (P T : Finset ι) (B : Perm ι → ι → ℝ) :
    avg u (gap P T B (avg u (success P T))) =
      avg u (fun π => success P T π * score P B π) +
      4 * (avg u (success P T) * Real.log (avg u (success P T))) -
      avg u (success P T) * avg u (charge P B) := by
  unfold gap
  simp only [mul_add]
  rw [avg_sub,avg_add,avg_right u _ (4*_ ),avg_left]
  ring

lemma continuous_gap (P T : Finset ι) (B : Perm ι → ι → ℝ) :
    Continuous (fun u => avg u (gap P T B (avg u (success P T)))) := by
  simp_rw [avg_gap]
  exact ((continuous_avg _).add (continuous_const.mul
    (Real.continuous_mul_log.comp (continuous_avg _)))).sub
    ((continuous_avg _).mul (continuous_avg _))

def eligible (P T : Finset ι) (v : ι → V) (σ : Perm ι) :=
  {u : Perm ι → ℝ | UnitLaw u ∧ Fixed v u σ ∧ Robust P T u}

lemma eligible_closed (P T : Finset ι) (v : ι → V) (σ : Perm ι) :
    IsClosed (eligible P T v σ) := by
  have h1 : IsClosed {u : Perm ι → ℝ | UnitLaw u} := by
    simp only [show ∀ u : Perm ι → ℝ, UnitLaw u ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 from
      fun _ => ⟨fun h => ⟨h.nn,h.prob⟩,fun h => ⟨h.1,h.2⟩⟩,ofPred_and,ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have h2 : IsClosed {u : Perm ι → ℝ | Fixed v u σ} := by
    have hf (u : Perm ι → ℝ) : Fixed v u σ ↔
        ∀ π, (¬∀ i, v (π i) = v (σ i)) → u π = 0 := by
      unfold Fixed
      grind
    simp only [hf,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have h3 : IsClosed {u : Perm ι → ℝ | Robust P T u} := by
    simp only [Robust,Entropy,ofPred_forall]
    exact isClosed_iInter fun τ => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_le ((continuous_gap P T B).comp (show Continuous (fun u => frame u τ) from
        continuous_pi fun _ => continuous_apply _)) continuous_const
  exact h1.inter (h2.inter h3)

lemma eligible_compact (P T : Finset ι) (v : ι → V) (σ : Perm ι) :
    IsCompact (eligible P T v σ) := by
  refine (isCompact_Icc (a := (0 : Perm ι → ℝ)) (b := 1)).of_isClosed_subset
    (eligible_closed _ _ _ _) ?_
  intro u hu
  exact ⟨hu.1.nn,fun π => (Finset.single_le_sum (f := u)
    (fun i _ => hu.1.nn i) (Finset.mem_univ π)).trans hu.1.prob.le⟩

lemma eligible_point (P T : Finset ι) (v : ι → V) (σ : Perm ι) :
    point σ ∈ eligible P T v σ := by
  refine ⟨point_unit σ,?_,point_robust P T σ⟩
  intro π hπ i
  have hh : π = σ := by simpa [point] using hπ
  rw [hh]

end Bulk.Wire
