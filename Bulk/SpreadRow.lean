module

public import Bulk.SpreadSeed
public import Bulk.LocalFibers

/-! # A periodic charge for each particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spread

open MeasureTheory Finset Classical Metric
open scoped ENNReal
open FieldBound Local

variable {n m : ℕ} {A L r d M : ℝ} {v : Space → ℝ≥0∞}

abbrev Rows (n : ℕ) := Fin n → (Fin n → Space) → ℝ

structure Safe (C : Rows n) (L A : ℝ) : Prop where
  meas : ∀ i, Measurable (C i)
  per : ∀ i, IsPeriodic L (C i)
  nn : ∀ i X, 0 ≤ C i X
  cap : ∀ i X, C i X ≤ A

variable {C : Rows n} {φ : Space → ℝ}

lemma Safe.bdd (h : Safe C L A) (i : Fin n) (X) : |C i X| ≤ A := by
  rw [abs_of_nonneg (h.nn i X)];exact h.cap _ _

def shifted (C : Rows n) (r : ℝ) (i : Fin n) (X : Fin n → Space) :=
  avg r fun z => C i (X + Pi.single i z)

def update (C : Rows n) (A r : ℝ) (i : Fin n) (X : Fin n → Space) :=
  min (A / 64) (shifted C r i X)

lemma Safe.next (h : Safe C L A) (hr : 0 < r) (ha : 0 ≤ A) :
    Safe (update C A r) L (A/64) := by
  refine ⟨fun i => ?_, fun i X u => ?_,fun i X => le_min (by positivity)
    (avg_nonneg hr (fun _ => h.nn _ _)), fun i X => min_le_left _ _⟩
  · exact measurable_const.min (avg_meas _ ((h.meas i).comp
      (measurable_fst.add ((single_meas i).comp measurable_snd))))
  · have he (z : Space) :
        C i ((fun j => X j + period L (u j)) + Pi.single i z) =
          C i (X+Pi.single i z) := by
      refine Eq.trans ?_ (h.per i (X+Pi.single i z) u)
      exact congrArg (C i) (funext fun j => by simp only [Pi.add_apply]; abel)
    simp only [update, shifted, avg, he]

def Protect (C : Rows n) (φ : Space → ℝ) :=
  ∀ i j, i ≠ j → ∀ X : Fin n → Space, φ (X i - X j) ≤ C i X

lemma Safe.move (h : Safe C L A) (r : ℝ) (X : Fin n → Space) (i : Fin n) :
    IntegrableOn (fun z => C i (X+Pi.single i z)) (ball (0:Space) (2*r)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Space) (2*r))) := finite_ball _
  exact Integrable.of_bound ((h.meas i).comp
    (measurable_const.add (single_meas i))).aestronglyMeasurable A
    (.of_forall fun z => by rw [Real.norm_eq_abs];exact h.bdd _ _)

lemma Protect.next (h : Protect C φ) (hu : Safe C L A) (g : Seed φ A r M) (hr : 0 < r) :
    Protect (update C A r) (smooth r φ) := by
  intro i j hij X
  refine le_min (g.peak hr _) (div_le_div_of_nonneg_right
    (integral_mono ((g.int.comp_add_left (X i - X j)).integrableOn)
      (hu.move r X i) fun z => ?_) (vol_pos (by positivity)).le)
  have he := h i j hij (X + Pi.single i z)
  simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij.symm,add_zero] at he
  convert he using 2
  abel

end Bulk.Spread
