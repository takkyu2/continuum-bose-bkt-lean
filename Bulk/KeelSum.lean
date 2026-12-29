module

public import Bulk.KeelDiags

/-! # Exact array integrals for endpoint events -/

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

def Detect (F : Space → Space → Prop) : Prop :=
  MeasurableSet {p : Space × Space | F p.1 p.2}

lemma Detect.test_meas (hF : Detect F) : Measurable (Function.uncurry (test F)) :=
  Measurable.ite hF measurable_const measurable_const

lemma charge_meas (L t : ℝ) (hF : Detect F) (hJ : Measurable J)
    (e : Deck.Map (Fin n) k r) (hn : n = r*(k+1)+m) :
    Measurable (charge L t F e hn J) := by
  rw [funext (view L t F e hn J)]
  exact ((pair_meas hF.test_meas hJ L t (fromZero k)).comp (by fun_prop)).add
    ((pair_meas hF.test_meas hJ L t (toLast k)).comp (by fun_prop))

def both (L t : ℝ) (F : Space → Space → Prop) (r m : ℕ) (J : Vec Space (r+m) → ℝ≥0∞) :=
  project L (marginal L t (test F)) r m J + project L (marginal L t (flip (test F))) r m J

lemma charge_int (hL : 0 < L) (ht : 0 < t) (hF : Detect F) (hJ : Measurable J)
    (e : Deck.Map (Fin n) (j+1) r) (hn : n = r*(j+1+1)+m) :
    (∫⁻ P, charge L t F e hn J P ∂Measure.pi fun _ => box L) =
      both L ((j+1:ℕ)*t) F r m J := by
  rw [funext (view L t F e hn J)]
  let w := finish e hn
  let f := pairWeight L t (test F) (fromZero (j+1)) J
  let g := pairWeight L t (test F) (toLast (j+1)) J
  change (∫⁻ P, f (P ∘ w) + g (P ∘ w) ∂Measure.pi fun _ => box L) = _
  rw [lintegral_add_left (show Measurable (fun P : Vec Space n => f (P ∘ w)) from
    (pair_meas hF.test_meas hJ L t (fromZero _)).comp (by fun_prop)),
    lintegral_comp_relabel w f,lintegral_comp_relabel w g,both]
  exact congrArg₂ (· + ·) (push hL ht hF.test_meas hJ j) (push_flip hL ht hF.test_meas hJ j)

def diag (v : Space → ℝ≥0∞) (L t : ℝ) (P : Vec Space n) := symHeat v L t P P

lemma diag_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Measurable (diag (n:=n) v L t) :=
  Lagoon.phys_meas hv hL ht measurable_id measurable_id

end Bulk.Keel
