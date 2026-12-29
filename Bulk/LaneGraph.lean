module

public import Bulk.RoadBound
public import Bulk.RouteEstimate

/-! # Dependence of the positive remainder on the incident rows -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}


def graph (L r : ℝ) (Y : ι → Space) : SimpleGraph ι where
  Adj i w := i ≠ w ∧ torusNorm L (Y w - Y i) ≤ 5*r
  symm := by
    constructor
    intro i w he
    exact ⟨he.1.symm,by rw [Choice.torusNorm_sub_comm];exact he.2⟩
  loopless := by exact ⟨fun i he => he.1 rfl⟩

def mask (X Y : ι → Space) (S : Finset ι) (i : ι) := if i ∈ S then Y i else X i

variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space}

set_option maxHeartbeats 600000 in
lemma masked (F : Fit ha v C R L h r s A H)
    (e : ∀ i, Link L h r s H (k+1) E (X i) (Y i))
    (S : Finset ι) (l : ℕ) (q : ℝ) :
    remainder ha F.meas L F.step r l E X (mask X Y S) (graph L r (mask X Y S)) q S =
      remainder ha F.meas L F.step r l E X Y (graph L r Y) q S := by
  have h₁ (i : ι) (hi : i ∈ S) : mask X Y S i = Y i := ite_eq_left hi
  have h₂ (i : ι) : Link L h r s H (k+1) E (X i) (mask X Y S i) := by
    unfold mask
    split
    · exact e i
    refine ⟨?_,(e i).start,(e i).start⟩
    rw [sub_self]
    have he := Choice.torusNorm_le L 0 0
    rw [period_zero,add_zero,norm_zero] at he
    refine he.trans ?_
    exact (torusNorm_nonneg L _).trans (e i).near
  let : ∀ i, IsProbabilityMeasure (kernels ha v L h r l E X (mask X Y S) i) :=
    fun i => F.probability (h₂ i) l
  let : ∀ i, IsProbabilityMeasure (kernels ha v L h r l E X Y i) :=
    fun i => F.probability (e i) l
  have he : ∀ i ∈ S, kernels ha v L h r l E X (mask X Y S) i = kernels ha v L h r l E X Y i :=
    fun i hi => by simp only [kernels,h₁ i hi]
  refine (system F.meas L F.step l (k+1) j).restrict _ (graph L r (mask X Y S)) q S he ?_
  intro i hi w hw
  simp only [graph,h₁ i hi,h₁ w hw]

end Bulk.Lane
