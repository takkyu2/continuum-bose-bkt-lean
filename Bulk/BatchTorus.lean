module

public import Bulk.BatchPaid
public import Bulk.BatchCross
public import Bulk.PieceBoundsVariance

/-! # Two disjoint sets of indistinguishable middle points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open PieceBounds
variable {m n k : ℕ} {L r : ℝ}

def Orbit (L : ℝ) (x y : Fin n → Space) :=
  ∃ (σ : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ), y = fun i => x (σ i) + period L (u i)

def apart (L r : ℝ) (x : Fin m → Space) (y : Fin n → Space) : ℝ :=
  if ∀ i j, r < torusNorm L (x i-y j) then 1 else 0

lemma apart_flip (L r : ℝ) (x : Fin m → Space) (y : Fin n → Space) :
    apart L r x y = apart L r y x := by
  have he : (∀ i j, r < torusNorm L (x i-y j)) ↔ (∀ j i, r < torusNorm L (y j-x i)) := by
    simp_rw [Choice.torusNorm_sub_comm L (x _)]
    exact forall_comm
  unfold apart;exact if_congr he rfl rfl

lemma apart_cross (m n : ℕ) (L r : ℝ) :
    Cross (Orbit L) (apart (m:=m) (n:=n) L r) := by
  constructor
  · unfold Function.uncurry apart
    apply Measurable.ite _ measurable_const measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((Choice.measurable_torusNorm L).comp (by fun_prop))
  · rintro y x z ⟨σ,u,rfl⟩
    have he (i) (j) :
        torusNorm L (x (σ i) + period L (u i) - y j) = torusNorm L (x (σ i)-y j) := by
      rw [add_sub_right_comm,Choice.torusNorm_add_period]
    simp only [apart,he]
    have hp := σ.surjective.forall (p := fun i => ∀ j, r < torusNorm L (x i-y j))
    exact if_congr hp.symm rfl rfl
  · intro x y;unfold apart;split <;>simp
  · intro x y;unfold apart;split <;>simp

lemma left_still {Z : Type} (e : Fin m ⊕ Fin n ≃ Fin k) {g : (Fin k → Space) → Z}
    (hg : Still (Orbit L) g) (y : Fin n → Space) :
    Still (Orbit L) (fun x => g (glue e x y)) := by
  rintro x x' ⟨σ,u,rfl⟩
  exact hg _ _ ⟨e.permCongr (Equiv.sumCongr σ (Equiv.refl _)),
    fun i => (Sum.elim u 0) (e.symm i),funext (glue_perm e L x y σ u)⟩

lemma right_still {Z : Type} (e : Fin m ⊕ Fin n ≃ Fin k) {g : (Fin k → Space) → Z}
    (hg : Still (Orbit L) g) (x : Fin m → Space) :
    Still (Orbit L) (fun y => g (glue e x y)) := by
  rintro y y' ⟨σ,u,rfl⟩
  refine hg _ _ ⟨e.permCongr (Equiv.sumCongr (Equiv.refl _) σ),
    fun i => (Sum.elim (0 : Fin m → Fin 3 → ℤ) u) (e.symm i),?_⟩
  funext i
  obtain ⟨j | j,rfl⟩ := e.surjective i
  · simp [Equiv.permCongr_apply,Unfold.period_zero]
  · simp [Equiv.permCongr_apply]

end Bulk.Batch
