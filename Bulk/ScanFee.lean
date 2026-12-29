module

public import Bulk.ScanMoment

/-! # An ordered test with a cap on the number of visiting paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

abbrev Box (k : ℕ) := Fin 3 → ZMod k

/-- A pairwise charge. Its size is controlled after integrating a single pair
of endpoints in a local neighbourhood. -/
structure Fee (L : ℝ) (r : ℕ) where
  cost : Arm r → Space → Space → ℝ≥0∞
  meas : Measurable fun p : Arm r × Space × Space => cost p.1 p.2.1 p.2.2
  per : ∀ w a z (u u' : Fin 3 → ℤ),
    cost (fun l => w l + period L u) (a + period L u') (z + period L u') = cost w a z

def Fee.Small (f : Fee L r) (δ ε : ℝ) :=
  ∀ w (b : Space), ∫⁻ a in ball b 1, ∫⁻ z, kernel δ (z-a) * f.cost w a z ≤ ENNReal.ofReal ε

def observers (L : ℝ) (x : Box k) (W : Fin n → Arm r) (I : Finset (Fin n)) :=
  I.filter fun l => Visits L 150 x (W l)

def flagged (f : Fee L r) (I : Finset (Fin n)) (W : Fin n → Arm r) (x : Box k)
    (a z : Space) (A : ℝ) (p : ℝ≥0∞) : Prop :=
  boxOf L k a ∈ boxNear 1 {x} ∧ ‖z-a‖ ≤ L/k ∧
  ((observers L x W I).card : ℝ) ≤ A ∧ p ≤ ∑ l ∈ observers L x W I, f.cost (W l) a z

def alert (f : Fee L r) (U : Finset (Box k)) (A : ℝ) : Charges n r :=
  fun i W a z => if ∃ x ∈ U, flagged f (Finset.Iio i) W x a z A 1 then 1 else 0

def failed (f : Fee L r) (A : ℝ) (W : Fin n → Arm r) (x : Box k) :=
  univ.filter fun i => flagged f (univ.erase i) W x (W i 0) (W i (Fin.last r)) A 2

variable {f : Fee L r} {W W' : Fin n → Arm r} {x : Box k} {i : Fin n}

lemma same_past (h : ∀ l, l < i → W l = W' l) :
    observers L x W (Finset.Iio i) = observers L x W' (Finset.Iio i) := by
  unfold observers
  exact Finset.filter_congr fun l hl => by rw [h l (Finset.mem_Iio.mp hl)]

lemma same_flag (h : ∀ l, l < i → W l = W' l) (a z) :
    flagged f (Finset.Iio i) W x a z A 1 ↔ flagged f (Finset.Iio i) W' x a z A 1 := by
  have he : ∑ l ∈ observers L x W (Finset.Iio i), f.cost (W l) a z =
      ∑ l ∈ observers L x W' (Finset.Iio i), f.cost (W' l) a z := by
    exact Finset.sum_congr (same_past h) fun l hl => by rw [h l (Finset.mem_Iio.mp (mem_filter.mp hl).1)]
  rw [flagged,flagged, he, same_past (L:=L) (x:=x) h]

lemma nonneg (f : Fee L r) (U : Finset (Box k)) (A : ℝ) (i : Fin n) (W a z) :
    0 ≤ alert f U A i W a z := by unfold alert;split <;> norm_num

lemma periodic (f : Fee L r) (hL : 0 < L) (A : ℝ) (x : Box k) (W : Fin n → Arm r)
    (u : Fin n → Fin 3 → ℤ) :
    failed f A (fun i l => W i l + period L (u i)) x = failed f A W x := by
  have he (i : Fin n) :
      observers L x (fun i l => W i l + period L (u i)) (univ.erase i) = observers L x W (univ.erase i) :=
    Finset.filter_congr fun l _ => visits_add_period hL _ _ _ _
  unfold failed
  refine Finset.filter_congr fun i _ => ?_
  simp only [flagged, he, FieldBound.boxOf_add_period hL, add_sub_add_right_eq_sub, f.per]

end Bulk.Scan
