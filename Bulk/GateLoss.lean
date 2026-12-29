module

public import Bulk.GateSupply

/-! # A single charge for lack of strings or a crowded initial slice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gate
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}


lemma measurable_bad (L h A b M D : ℝ) (O : Fin m → Space) (k j : ℕ) (π : Perm (Fin n)) :
    Measurable (bad (j:=j) L h A b M D O k π) := by
  have hp : Measurable (population (n:=n) L A O) :=
    Finset.measurable_sum _ fun i _ => (Marsh.field_meas L A O).comp (measurable_pi_apply i)
  have hs : Measurable (seen (n:=n) (j:=j) L h A b O k) := by
    unfold seen
    exact Finset.measurable_sum _ fun u _ =>
      measurable_const.mul (hp.comp (f:=fun P : Paths n j => fun i => P i u) (by fun_prop))
  have hc : MeasurableSet {Y : Paths n j | Calm L h A b M D O k Y} :=
    (measurableSet_le (hp.comp (Anchor.head_meas n j)) measurable_const).inter
      (measurableSet_le hs measurable_const)
  exact Measurable.ite hc.compl measurable_const measurable_const

def Available (L h R A r s H b N D : ℝ) (O : Fin m → Space) (k : ℕ)
    (π : Perm (Fin n)) (Y : Paths n j) :=
  population L A O (Harbor.head Y) ≤ D ∧ Many L h R r s H b N O k π Y

def miss (L h R A r s H b N D : ℝ) (O : Fin m → Space) (k : ℕ)
    (π : Perm (Fin n)) (Y : Paths n j) :=
  Deck.flag (¬Available L h R A r s H b N D O k π Y)

lemma losses (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hb : 0 < b) (hl : b ≤ L)
    (hH : 0 < H) (ho : Cane.Separated L A O) (ha : 0 < A) (hr : 3*r ≤ 2*A)
    (hs : 2*R+s ≤ 2*A) (hu : 0 ≤ s) (hx : 2*(M*D) ≤ H*N) (T : ℝ) (k n j : ℕ) :
    sample hv hL T n j (miss L h R A r s H b N D O (k+1)) ≤
      sample hv hL T n j (bad L h A b M D O (k+1)) +
      sample hv hL T n j (Port.loss L R b s (2*N) O k) := by
  conv_rhs => lhs;rw [← one_mul (sample ..),← fac_zero]
  refine Quay.compare hv hL (measurable_bad L h A b M D O (k+1) j) ?_
  intro π Y
  rw [fac_zero,one_mul]
  unfold miss bad Deck.flag Port.loss
  split
  next hm =>
    split
    · exact le_add_right le_rfl
    next he =>
      have he' := of_not_not he
      split
      next hg =>
        exact (hm ⟨he'.1,supply hh hb hl hH ho ha hr hs hu hg (by linarith [he'.2])⟩).elim
      exact le_add_left le_rfl
  exact zero_le

end Bulk.Gate
