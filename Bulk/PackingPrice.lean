module

public import Bulk.PackingSlice
public import Bulk.PackingDefect

/-! # An integrated conditional bound uniform in the arm and the time mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

def price (B A ζ τ r C M δ : ℝ) :=
  2*τ * (A*(M*toll B τ ζ)) + 2*r^2 * (C*(8/ζ^3)) +
  (4/√τ) * (C*8) + δ * (M*(C/r^3))

variable {A τ : ℝ} {b c : ι → Space} {μ : ι → Measure (Trace j)} [∀ i, IsProbabilityMeasure (μ i)] {C M δ : ℝ}

lemma Family.total (f : Family v L ζ A h B b c μ) (d : Scales v B τ r C M)
    (hd : (j+1:ℝ)*h ≤ δ)
    (S : Finset ι) (i : ι) (hi : i ∉ S) (hM : (S.card : ℝ) ≤ M)
    (m : ℕ) (w : Trace j) (hw : w 0 = b i) :
    ∑ k ∈ S, ∫ y, 1-Real.exp (-legEnergy v L h m w y) ∂μ k ≤
      price B A ζ τ r C M δ + (A*τ)*occupation h τ ζ (b i) (c i) w := by
  refine (Finset.sum_le_sum fun k hk => f.edge i k (fun he => hi (he.symm ▸ hk)) m w hw).trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun l _ => f.slice d S i hi hM m w l) ?_
  have hc := d.nn
  have hr := d.radius
  have hm : 0 < M := one_pos.trans_le d.size
  have hz := f.gd.sep
  have hp := d.start
  have ha := f.gd.pos
  have hh := f.step
  have ht := toll_pos B hp hz
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hu : (j:ℝ)*h ≤ δ := by linarith
  have hE : A*(∑ l : Fin j, sample h τ ζ (b i) (c i) l w) =
      (A*τ)*occupation h τ ζ (b i) (c i) w := by
    unfold occupation;field_simp
  have h1 := mul_le_mul_of_nonneg_right (duration_sum hh hp j)
    (show 0 ≤ A*(M*toll B τ ζ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (duration_sum hh (pow_pos hr 2) j)
    (show 0 ≤ C*(8/ζ^3) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (sum_singular hh hp j) (show 0 ≤ C*8 by positivity)
  have h4 := mul_le_mul_of_nonneg_right hu (show 0 ≤ M*(C/r^3) by positivity)
  unfold price
  linarith only [h1,h2,h3,h4,hE]

end Bulk.Packing
