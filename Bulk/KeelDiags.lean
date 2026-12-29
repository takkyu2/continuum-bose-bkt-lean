module

public import Bulk.KeelProject

/-! # The two projected single-endpoint moments from a common array -/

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

def flip (M : Space → Space → ℝ≥0∞) (x y : Space) := M y x

lemma flip_meas (hM : Measurable (Function.uncurry M)) :
    Measurable (Function.uncurry (flip M)) := hM.comp measurable_swap

def pairWeight (L t : ℝ) (M : Space → Space → ℝ≥0∞)
    (w : Rows k r m ≃ Frame k r m) (J : Vec Space (r+m) → ℝ≥0∞) (P : Layout k r m) :=
  bundle L t M P * J (ends w P)

lemma pair_meas (hM : Measurable (Function.uncurry M)) (hJ : Measurable J)
    (L t : ℝ) (w : Rows k r m ≃ Frame k r m) :
    Measurable (pairWeight L t M w J) :=
  (bundle_meas hM _ _).mul (hJ.comp (ends_meas _))

lemma push_flip (hL : 0 < L) (ht : 0 < t) (hM : Measurable (Function.uncurry M))
    (hJ : Measurable J) (j : ℕ) :
    (∫⁻ P : Layout (j+1) r m, pairWeight L t M (toLast _) J P
      ∂Measure.pi fun _ => box L) =
    project L (marginal L ((j+1:ℕ)*t) (flip M)) r m J := by
  have hh := lintegral_comp_relabel (ν:=box L) (mirror (j+1) r m)
    (pairWeight L t (flip M) (fromZero _) J)
  refine Eq.trans ?_ (hh.trans (push hL ht (flip_meas hM) hJ j))
  refine lintegral_congr fun P => ?_
  unfold pairWeight flip
  rw [mirror_ends,mirror_bundle]

def charge (L t : ℝ) (F : Space → Space → Prop)
    (e : Deck.Map (Fin n) k r) (hn : n = r*(k+1)+m) (J : Vec Space (r+m) → ℝ≥0∞)
    (P : Vec Space n) :=
  (holds F e P * links L t e P) * (J (endVec (source e hn) P)+J (endVec (sink e hn) P))

lemma view (L t : ℝ) (F : Space → Space → Prop) (e : Deck.Map (Fin n) k r)
    (hn : n = r*(k+1)+m) (J : Vec Space (r+m) → ℝ≥0∞) (P : Vec Space n) :
    charge L t F e hn J P =
      pairWeight L t (test F) (fromZero _) J (P ∘ finish e hn) +
      pairWeight L t (test F) (toLast _) J (P ∘ finish e hn) := by
  rw [charge,pairWeight,pairWeight,bundle_at,mul_add]
  rfl

end Bulk.Keel
