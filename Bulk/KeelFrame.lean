module

public import Bulk.KeelRow
public import Bulk.KeelTest

/-! # Reading the two Gram diagonals from one family of disjoint strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}

abbrev Layout (k r m : ℕ) := Frame k r m → Space

def bundle (L t : ℝ) (M : Space → Space → ℝ≥0∞) (P : Layout k r m) :=
  ∏ i : Fin r, M (P (.inl (i,0))) (P (.inl (i,Fin.last k))) *
    LoopBounds.inner L t (fun u : Fin (k+1) => P (.inl (i,u)))

def ends (w : Rows k r m ≃ Frame k r m) (P : Layout k r m) : Vec Space (r+m) :=
  fun l => P (w (.inr (finSumFinEquiv.symm l)))

lemma bundle_meas (hM : Measurable (Function.uncurry M)) (L t : ℝ) :
    Measurable (bundle (k:=k) (r:=r) (m:=m) L t M) := by
  refine Finset.measurable_prod _ fun i _ => Measurable.mul ?_ ?_
  · exact hM.comp (f:=fun P : Layout k r m => (P (.inl (i,0)),P (.inl (i,Fin.last k)))) (by fun_prop)
  · exact (measurable_inner L t).comp (by fun_prop)

@[fun_prop] lemma ends_meas (w : Rows k r m ≃ Frame k r m) : Measurable (ends w) := by
  unfold ends;fun_prop

def test (F : Space → Space → Prop) (x y : Space) := flag (F x y)

lemma bundle_at (L t : ℝ) (F : Space → Space → Prop) (P : Vec Space n)
    (e : Deck.Map (Fin n) k r) (hn : n = r*(k+1)+m) :
    bundle L t (test F) (P ∘ finish e hn) = holds F e P * links L t e P := by
  rw [bundle,prod_mul_distrib]
  rfl

def mirror (k r m : ℕ) : Perm (Frame k r m) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)

lemma mirror_bundle (L t : ℝ) (M : Space → Space → ℝ≥0∞) (P : Layout k r m) :
    bundle L t (fun x y => M y x) (P ∘ mirror k r m) = bundle L t M P := by
  refine prod_congr rfl fun i _ => ?_
  have he := reversed L t (fun u : Fin (k+1) => P (.inl (i,u)))
  simp only [Function.comp_apply,mirror,Equiv.sumCongr_apply,Equiv.prodCongr_apply,
    Sum.map_inl,Prod.map,Equiv.refl_apply,Fin.revPerm_apply,Fin.rev_zero,Fin.rev_last]
  exact congrArg (M (P (.inl (i,0))) (P (.inl (i,Fin.last k))) * ·) he

lemma mirror_ends (P : Layout k r m) :
    ends (fromZero k) (P ∘ mirror k r m) = ends (toLast k) P := by
  funext l
  unfold ends
  cases finSumFinEquiv.symm l <;> simp [mirror]

end Bulk.Keel
