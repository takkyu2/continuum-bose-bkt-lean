module

public import Bulk.OpalReady

/-! # Partition probabilities for finitely many samples in a single sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Opal
open MeasureTheory Set Classical Wire Agate Half Half.Flux Half.Fibre
open BoseGas2D.Gas (orbit)
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T A H ε η δ z h c M : ℝ} {n k : ℕ} {w : Wind}
variable {J : Type} [Fintype J] [DecidableEq J]
open Ewens

def sample (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Wind) (F : RelationTest J) :=
  meanOn v L T {w} (expectation (flat (Fin (n+1))) F)

lemma total_mean (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Wind) :
    meanOn v L T {w} (total (ι:=Fin (n+1))) =
      ((n+1:ℕ):ℝ) * label v L T n w (fun t => t) := by
  rw [label,mul_div_cancel₀ _ (by positivity)]
  exact congrArg (meanOn v L T {w}) (funext total_eq)

lemma probe (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Wind) (F : RelationTest J) (c M : ℝ) :
    meanOn v L T {w} (fun π : Perm (Fin (n+1)) => M⁻¹ * Ewens.target c F π) =
      M⁻¹ * (((n+1:ℕ):ℝ) * sample v L T n w F +
        weight J / c * (((n+1:ℕ):ℝ) * label v L T n w (fun t => t))) := by
  simp only [Ewens.target,Fintype.card_fin,mean_scale,mean_add,total_mean,sample]

lemma sample_other (hr : Ready v L T n w η) (F : RelationTest J) :
    sample v L T n w (other F) = 1 - sample v L T n w F := by
  have he (π : Perm (Fin (n+1))) :
      expectation (flat _) (other F) π + expectation (flat _) F π = 1 := by
    unfold expectation Ewens.observe other
    rw [← avg_add]
    simp only [sub_add_cancel,(iid_unit J (flat_unit (Fin (n+1)))).const]
  rw [eq_sub_iff_add_eq,sample,sample,← mean_add]
  simp_rw [he]
  exact mean_const hr.sector _

theorem finite (J : Type) [Fintype J] [DecidableEq J] (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {v L T n w}, Ready v L T n w η →
      ∀ F : RelationTest J, Bounded F → |sample v L T n w F - reference F| ≤ ε := by
  have hw := Ewens.weight_nn J
  let c := ε/(2*(weight J+1))
  have hc : 0 < c := by unfold c; positivity
  have hcost : weight J*c ≤ ε/2 := by
    have h1 : c * (2*(weight J+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨M,hM,hest⟩ := Ewens.estimate J hc
  let β := weight J / c
  have hβ : 0 ≤ β := div_nonneg hw hc.le
  let η := ε/(2*(β+M/2))
  have hη : 0 < η := by unfold η;positivity
  have hη' : η * (2*(β+M/2)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨η,hη,fun {v L T n w} hr => ?_⟩
  have aux (F : RelationTest J) (hF : Bounded F) :
      sample v L T n w F ≤ reference F + ε := by
    have ht' := hr.tests _ _ _ (hest hF n)
    rw [Nat.cast_one,one_mul,probe,Ewens.limit] at ht'
    have h₁ := drop_cost (N:=((n+1:ℕ):ℝ)) (a:=reference F) (b:=weight J*c)
      (y:=sample v L T n w F) (by positivity) hM hr.low hβ ht'
    linarith only [h₁,hcost,hη']
  intro F hF
  have h₂ := aux _ (other_bound hF)
  rw [sample_other hr,ref_other] at h₂
  exact abs_le.mpr ⟨by linarith,sub_le_iff_le_add'.mpr (aux _ hF)⟩

end Bulk.Opal
