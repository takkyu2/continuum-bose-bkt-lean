module

public import Bulk.YardMeas

/-! # Measurable charges in terms of the original marks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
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


open Survive (measurable_card_filter measurableSet_forall_fin)
open Quay (constant distance)

lemma fits_meas (L h B r u H : ℝ) (o : Space) (k : ℕ) (π : Perm (Fin n)) (i : Fin n) :
    MeasurableSet {P : Paths n j | Fits L h B r u H o k π P i} := by
  have hs : Measurable (fun P : Paths n j => start P i) := by unfold Gate.start;fun_prop
  have ht : Measurable (fun P : Paths n j => stop π P k i) := by unfold stop;fun_prop
  simp only [Fits,Gate.cheap,Set.setOf_and]
  refine (constant _).inter ((measurableSet_lt (distance hs measurable_const _) measurable_const).inter
    ((measurableSet_lt (distance ht hs _) measurable_const).inter
      (MeasurableSet.inter ?_ ((measurableSet_le (hazard_meas hs measurable_id _ _ _ _)
        measurable_const).inter (measurableSet_le (hazard_meas ht measurable_id _ _ _ _) measurable_const)))))
  exact measurableSet_forall_fin fun t => measurableSet_forall_fin fun w =>
    measurableSet_le (distance (by fun_prop) hs L) measurable_const

lemma poor_meas (L h B r u H b D : ℝ) (c k : ℕ) (W : Finset (Fin n)) (O : Point → Space)
    (π : Perm (Fin n)) (z : Point) :
    MeasurableSet {P : Paths n j | poor L h B r u H b D c k W O π P z} := by
  unfold poor Road.strong
  refine measurableSet_lt (measurable_card_filter univ fun i => ?_) measurable_const
  rw [Set.setOf_and]
  exact (fits_meas ..).inter (light_meas ..)

lemma payment_meas (L h B r u H b D : ℝ) (c k g p f : ℕ) (ε : ℝ) (K : ℝ≥0∞)
    (W : Finset (Fin n)) (O : Point → Space) (π : Perm (Fin n)) :
    Measurable (payment (j:=j) L h B r u H b D c k g p f ε K W O π) := by
  have hu (I : Finset Point) : Measurable (fun P : Paths n j =>
      due K (poor L h B r u H b D c k W O π P) I) := by
    unfold due
    exact Finset.measurable_fun_prod _ fun z _ =>
      Measurable.ite (poor_meas L h B r u H b D c k W O π z) measurable_const measurable_const
  have hm : Measurable (fun P : Paths n j => ∑ I ∈ (region g f).powerset,
      toll g p f ε I * due K (poor L h B r u H b D c k W O π P) I) :=
    Finset.measurable_fun_sum _ fun I _ => measurable_const.mul (hu I)
  exact (measurable_const (a:=ENNReal.ofReal (Tally.score W π))).add hm

end Bulk.Yard
