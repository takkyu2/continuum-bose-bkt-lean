module

public import Bulk.CabinFactor

/-! # Positive expansion at the level of interacting confined strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Haven
variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space} {G : SimpleGraph ι} {q : ℝ}


def remainder (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (L : ℝ) (hh : 0 < h)
    (r : ℝ) (l : ℕ) (E : Paths m j) (X Y : ι → Space) (G : SimpleGraph ι) (q : ℝ)
    (S : Finset ι) :=
  (system hv L hh l (k+1) j).weight (kernels ha v L h r l E X Y) G q S

def term (ha : a+1 = (k+1)*(j+1)) (hv : Measurable v) (L : ℝ) (hh : 0 < h)
    (r : ℝ) (l : ℕ) (E : Paths m j) (X Y : ι → Space) (G : SimpleGraph ι) (q : ℝ)
    (S : Finset ι) :=
  base ha v L h r l E X Y * remainder ha hv L hh r l E X Y G q S

theorem Loose.expand (f : Loose ha v C R L h r s A H b q D)
    (e : Family L h r s H b D (k+1) E X Y G) (l : ℕ) :
    gross ha v L h r l E X Y = ∑ S, term ha f.meas L f.step r l E X Y G q S ∧
    ∀ U : Finset ι, ∑ S : Finset ι with U ⊆ S, term ha f.meas L f.step r l E X Y G q S ≤
      (ENNReal.ofReal (3*q))^U.card * gross ha v L h r l E X Y := by
  letI : ∀ i, IsProbabilityMeasure (kernels ha v L h r l E X Y i) := fun i => f.probability (e.link i) l
  let V := system f.meas L f.step l (k+1) j
  let ν := kernels ha v L h r l E X Y
  have hs := V.sparse ν G f.posq f.halfq f.degree e.count (f.between e l)
  obtain ⟨he,hu⟩ := V.expand ν G (f.apart e.link e.far l) hs
  rw [f.factor e.link l]
  constructor
  · simp only [term,remainder,← Finset.mul_sum]
    exact congrArg (_ * ·) he
  intro U
  simp only [term,remainder,← Finset.mul_sum]
  rw [mul_left_comm ((ENNReal.ofReal (3*q))^U.card)]
  exact mul_le_mul_right (hu U) _

end Bulk.Cabin
