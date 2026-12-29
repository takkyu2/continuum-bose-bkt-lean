module

public import Bulk.DepotRows

/-! # The joint interior integral written with Lebesgue measure -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Depot
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)


variable [Fintype ι] [DecidableEq ι]

def joint (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (E : Paths m j) (P : ι → Paths n j) :=
  (∏ i, fac (-cost v L h l E (P i))) * fac (-pairSum (cross v L h l) P)

lemma joint_meas (hv : Measurable v) (L : ℝ) (hh : 0 < h) (l : ℕ) (E : Paths m j) (n : ℕ) :
    Measurable (joint v L h l E : (ι → Paths n j) → ℝ≥0∞) :=
  (Finset.measurable_fun_prod univ fun i _ =>
    (density_meas hv L h l E n).comp (measurable_pi_apply i)).mul
    ((system hv L hh l n j).raw_meas (ι:=ι))

def weight (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r : ℝ) (l : ℕ)
    (E : Paths m j) (X Y : ι → Space) (Q : ι → Vec Space a) :=
  (∏ i, price ha L h r (X i) (Y i) (Q i)) * joint v L h l E (group ha X Q)

lemma weight_meas (F : Fit ha v C R L h r s A H) (l : ℕ) (E : Paths m j) (X Y : ι → Space) :
    Measurable (weight ha v L h r l E X Y) :=
  (Finset.measurable_fun_prod univ fun i _ =>
    (price_meas ha L h r (X i) (Y i)).comp (measurable_pi_apply i)).mul
    ((joint_meas F.meas L F.step l E _).comp (group_meas ha X))

lemma integrate (F : Fit ha v C R L h r s A H) (l : ℕ) (E : Paths m j) (X Y : ι → Space) :
    (∫⁻ Q, weight ha v L h r l E X Y Q ∂Measure.pi fun _ => volumeRow L a) =
      gross ha v L h r l E X Y :=
  (all F X Y (joint_meas F.meas L F.step l E _)).symm

lemma weight_zero {X Y : ι → Space} {Q : ι → Vec Space a}
    (hn : ¬ ∀ i, Inside L r (X i) (group ha X Q i)) (v : Space → ℝ≥0∞) (h : ℝ) (l : ℕ)
    (E : Paths m j) :
    weight ha v L h r l E X Y Q = 0 := by
  obtain ⟨i,he⟩ := not_forall.mp hn
  rw [weight,prod_eq_zero (mem_univ i) (by
    rw [price,ite_eq_right (show ¬Inside L r (X i) (insideRow ha (X i) (Q i)) from he)]),zero_mul]

end Bulk.Depot
