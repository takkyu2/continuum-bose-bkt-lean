module

public import Bulk.PackingSum
public import Bulk.PackingOccupation

/-! # A conditional price at each inner time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

structure Scales (v : Space → ℝ≥0∞) (B τ r C M : ℝ) : Prop where
  start : 0 < τ
  radius : 0 < r
  bounded : r ≤ 1
  load : loadFactor v B ≤ C
  size : 1 ≤ M

variable {A τ : ℝ} {b c : ι → Space} {μ : ι → Measure (Trace j)} [∀ i, IsProbabilityMeasure (μ i)] {C M : ℝ}

lemma Scales.nn (d : Scales v B τ r C M) : 0 ≤ C := (loadFactor_nn v B).trans d.load

lemma Family.slice (f : Family v L ζ A h B b c μ) (d : Scales v B τ r C M)
    (S : Finset ι) (i : ι) (hi : i ∉ S) (hM : (S.card : ℝ) ≤ M)
    (m : ℕ) (w : Trace j) (l : Fin j) :
    h*(∑ k ∈ S, payment v L m (w l.succ) l (μ k)) ≤
      A*sample h τ ζ (b i) (c i) l w +
      duration h τ (span h l) * (A*(M*toll B τ ζ)) +
      duration h (r^2) (span h l) * (C*(8/ζ^3)) +
      (h*singular τ (span h l)) * (C*8) +
      h * (M*(C/r^3)) := by
  have hc := d.nn
  have hr := d.radius
  have hm : 0 < M := one_pos.trans_le d.size
  have hz := f.gd.sep
  have hp := d.start
  have ha := f.gd.pos
  have hh := f.step
  have ht := toll_pos B hp hz
  have hn := duration_nn hh τ (span h l)
  have hd := duration_nn hh (r^2) (span h l)
  have he := singular_nn τ (span h l)
  have hb : 0 ≤ sample h τ ζ (b i) (c i) l w :=
    mul_nonneg hn (far_bounds _ _ _).1
  by_cases ha' : span h l ≤ τ
  · refine le_trans (mul_le_mul_of_nonneg_left (f.early l ha' S i hi m w) hh.le) ?_
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)) (by positivity)
    unfold sample
    rw [show duration h τ (span h l)=h by rw [duration,if_pos ha']]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM ht.le)
      (mul_nonneg hh.le ha.le)]
  by_cases hl : span h l ≤ r^2
  · refine le_trans (mul_le_mul_of_nonneg_left (f.middle l hp (le_of_not_ge ha') S m (w l.succ))
      hh.le) (le_add_of_le_of_nonneg ?_ (by positivity))
    have h1 : loadFactor v B*(8/ζ^3+8*singular τ (span h l)) ≤
        C*(8/ζ^3+8*singular τ (span h l)) := mul_le_mul_of_nonneg_right d.load (by positivity)
    rw [show duration h (r^2) (span h l)=h by rw [duration,if_pos hl]]
    linarith only [mul_le_mul_of_nonneg_left h1 hh.le,
      mul_nonneg ha.le hb, show 0 ≤ duration h τ (span h l)*(A*(M*toll B τ ζ)) by positivity]
  refine le_trans (mul_le_mul_of_nonneg_left (f.late l hr d.bounded
    (le_of_not_ge hl) S m (w l.succ)) hh.le) (le_add_of_nonneg_of_le (by positivity) ?_)
  have h0 := loadFactor_nn v B
  gcongr
  exact d.load

end Bulk.Packing
