module

public import Bulk.FluxUniform
public import Bulk.EwensFinite

/-! # Centering the partition test separately at each winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gale
open Wire Classical Finset Function Ewens Half.Flux
open scoped ENNReal

variable {J : Type} [Fintype J] [DecidableEq J] {n k : ℕ}
    {v : Space → ℝ≥0∞} {L T d A ε c η M δ : ℝ}

def sample (F : Wind → RelationTest J) (n : ℕ) : Half.Flux.Test (n+1) :=
  fun w π => expectation (flat _) (F w) π

def centre (F : Wind → RelationTest J) (w : Wind) : RelationTest J :=
  fun R => (1/2:ℝ) * (F w R + (1-reference (F w)))

variable {F : Wind → RelationTest J}

lemma sample_bounded (hF : ∀ w, Bounded (F w)) (n : ℕ) : Limited (sample F n) := by
  refine limited_unit fun w π => ?_
  have hp := iid_unit J (flat_unit (Fin (n+1)))
  exact ⟨hp.nonneg fun _ => (hF _ _).1,hp.bound fun _ => (hF _ _).2⟩

lemma ref_bounded (hF : ∀ w, Bounded (F w)) (n : ℕ) :
    Limited (n:=n) (fun w _ => reference (F w)) :=
  limited_unit fun w _ => ref_mem (hF w)

lemma centre_bounded (hF : ∀ w, Bounded (F w)) (w : Wind) : Bounded (centre F w) := by
  intro R
  unfold centre
  have h₁ := hF w R
  have h₂ := ref_mem (hF w)
  constructor <;> linarith

lemma centre_ref (F : Wind → RelationTest J) (w : Wind) : reference (centre F w) = 1/2 := by
  simp only [reference,centre,avg_left,avg_add,(flat_unit (Perm J)).const]
  ring

lemma centre_sample (F : Wind → RelationTest J) (n : ℕ) (w : Wind) (π : Perm (Fin (n+1))) :
    sample (centre F) n w π = (1/2:ℝ) * (sample F n w π + (1-reference (F w))) := by
  unfold sample expectation Ewens.observe centre
  simp only [avg_left,avg_add,(iid_unit J (flat_unit (Fin (n+1)))).const]

lemma centre_mean (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (hF : ∀ w, Bounded (F w)) (n : ℕ) :
    mean v L T (sample (centre F) n) = (1/2:ℝ) * (mean v L T (sample F n) +
      (1 - mean (n:=n+1) v L T (fun w _ => reference (F w)))) := by
  have h : Limited (n:=n+1) (fun w _ => 1 - reference (F w)) :=
    limited_unit fun w _ => ⟨sub_nonneg.mpr (ref_mem (hF w)).2,sub_le_self _ (ref_mem (hF w)).1⟩
  have he : mean (n:=n+1) v L T (fun w _ => 1 - reference (F w)) =
      1 - mean (n:=n+1) v L T (fun w _ => reference (F w)) := by
    rw [eq_sub_iff_add_eq,← Half.Flux.add hv hl ht h (ref_bounded hF _)]
    simp only [sub_add_cancel,mean_const hv hl ht]
  rw [show sample (centre F) n = _ from funext fun w => funext (centre_sample F n w)]
  rw [scale,Half.Flux.add hv hl ht (sample_bounded hF n) h,he]

lemma test_cut (hF : ∀ w, Bounded (F w)) (n : ℕ) (c M : ℝ) :
    Limited (n:=n+1) (fun w π => M⁻¹ * target c (F w) π) := by
  simp only [target,Fintype.card_fin]
  exact (((sample_bounded hF n).scale _).add ((limited_const Ewens.total).scale _)).scale _

lemma test_mean (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (hF : ∀ w, Bounded (F w)) (n : ℕ) (c M : ℝ) :
    mean (n:=n+1) v L T (fun w π => M⁻¹ * target c (F w) π) =
      M⁻¹ * (((n+1:ℕ):ℝ) * mean v L T (sample F n) +
        Ewens.weight J / c * (((n+1:ℕ):ℝ) * Pearl.mean v L T n (fun t => t))) := by
  simp only [target,Fintype.card_fin]
  have he : mean (n:=n+1) v L T (fun _ π => Ewens.total π) =
      ((n+1:ℕ):ℝ) * Pearl.mean v L T n (fun t => t) := mean_total hv hl ht n
  change mean (n:=n+1) v L T (fun w π => M⁻¹ * (((n+1:ℕ):ℝ) * sample F n w π + Ewens.weight J / c * Ewens.total π)) = _
  rw [scale,Half.Flux.add hv hl ht ((sample_bounded hF n).scale _)
      ((limited_const Ewens.total).scale _),scale,scale,he]

end Bulk.Gale
