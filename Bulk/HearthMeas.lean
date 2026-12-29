module

public import Bulk.HearthSum

/-! # Measurability of both selection events -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hearth
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
open Gate (start)
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
variable {X Y : Fin n → Space} {Z : Paths (Yard.spare σ k G).card j}
open Yard
variable {V₁ V₂ : Finset Space} {ξ : ℝ} {O : Finset (Fin n)}


lemma low_meas (L h r ε : ℝ) (k : ℕ) (I : Finset (Fin n)) (π : Perm (Fin n)) (i : Fin n) :
    MeasurableSet {P : Paths n j | Low L h r ε k I π P i} := by
  have hs (w) : Measurable (fun P : Paths n j => Gate.start P w) := by unfold Gate.start;fun_prop
  have ht (w) : Measurable (fun P : Paths n j => stop π P (k+1) w) := by unfold stop;fun_prop
  unfold Low Kiln.Safe Forge.fee
  refine measurableSet_le (measurable_const.mul (Finset.measurable_sum _ fun u _ =>
    Finset.measurable_sum _ fun i' _ => Finset.measurable_sum _ fun w _ => ?_)) measurable_const
  unfold Forge.face
  split
  · exact wall_sum L r _ I (F:=Gate.start) hs (hs i) (show Measurable
      (fun P : Paths n j => strip π k P i i' u) by unfold strip;fun_prop)
  exact wall_sum L r _ I (F:=fun P => stop π P (k+1)) ht (ht i) (show Measurable
    (fun P : Paths n j => strip π k P i i' u) by unfold strip;fun_prop)

lemma checked_meas (L h r s H b D ε : ℝ) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (G : Finset (Fin n)) :
    MeasurableSet {P : Paths n j | Checked L h r s H b D ε k W I π P G} :=
  (admit_meas ..).inter (Survive.measurableSet_forall_mem G fun i => low_meas ..)

lemma both_meas (L h r s H b D ε : ℝ) (k : ℕ) (W I : Finset (Fin n))
    (π : Perm (Fin n)) (G : Finset (Fin n)) :
    MeasurableSet {P : Paths n j | Both L h r s H b D ε k W I π P G} := by
  refine (peak_meas ..).inter ((checked_meas ..).inter
    (Survive.measurableSet_forall_fin fun J => ?_))
  by_cases hh : J ⊆ G
  · simp [hh]
  simp only [hh,imp_false]
  exact (checked_meas (j:=j) L h r s H b D ε k W I π J).compl

end Bulk.Hearth
