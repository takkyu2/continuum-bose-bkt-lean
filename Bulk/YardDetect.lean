module

public import Bulk.YardPayment

/-! # Measurability of the two isolation tests and of the terminal degree -/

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


open Survive (measurable_card_filter measurableSet_forall_mem measurableSet_forall_fin measurableSet_imp)
open Quay (constant distance)

lemma isolated_meas {F : Paths n j → Fin n → Space} (hf : ∀ i, Measurable fun P => F P i)
    (L b : ℝ) (W : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {P | Road.Isolated L b (F P) W i} :=
  measurableSet_forall_mem W fun w => measurableSet_imp
    (measurableSet_le measurable_const (distance (hf w) (hf i) L))

lemma close_meas {F : Paths n j → Fin n → Space} (hf : ∀ i, Measurable fun P => F P i)
    (L r : ℝ) (W : Finset (Fin n)) (i : Fin n) :
    Measurable (fun P => ((Road.close L r (F P) W i).card:ℝ)) := by
  refine (measurable_of_countable (fun a : ℕ => (a:ℝ))).comp (measurable_card_filter W ?_)
  exact fun w => measurableSet_le (distance (hf w) (hf i) L) measurable_const

lemma light_meas (L r b D : ℝ) (π : Perm (Fin n)) (k : ℕ) (W : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {P : Paths n j | Road.Light L r b D π P k W i} := by
  have hm (w : Fin n) : Measurable (fun P : Paths n j => start P w) := by unfold Gate.start;fun_prop
  have hn (w : Fin n) : Measurable (fun P : Paths n j => stop π P k w) := by unfold stop;fun_prop
  simp only [Road.Light,Set.setOf_and]
  exact (constant _).inter ((isolated_meas (F:=Gate.start) hm L _ _ _).inter
    ((isolated_meas (F:=fun P => stop π P k) hn L _ _ _).inter
      (measurableSet_le (close_meas (F:=fun P => stop π P k) hn L r _ _) measurable_const)))

end Bulk.Yard
