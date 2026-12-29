module

public import Bulk.HullPrice

/-! # A factorial moment estimate for arbitrary measurable endpoint events -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Hull
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}
open Keel Basin Current Lagoon
variable {f : Space → ℝ} {α B A c u b x R ε η C H : ℝ} {K V U W : ℝ≥0∞} {hT : 0 < T}

def Paid (α u x : ℝ) (L t : ℝ) (M : Space → Space → ℝ≥0∞) (f : Space → ℝ) :=
  ∀ p, ENNReal.ofReal α * marginal L t M p ≤ ENNReal.ofReal u *
    (ENNReal.ofReal x * ENNReal.ofReal (f p))

lemma bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hn : n = r*(j+1+1)+m) (hF : Detect F)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x) (hx : 0 ≤ x)
    (hp : Paid α u x L ((j+1:ℕ)*(1/T)) (test F) f)
    (hq : Paid α u x L ((j+1:ℕ)*(1/T)) (Keel.flip (test F)) f) :
    Tide.trace hv hL hT (Keel.tail (n:=n) α (j+1) r F) ≤
      2*((ENNReal.ofReal u)^r * laplace v L T x f (r+m)) := by
  have hh := Keel.bound hv hL hT ha ha' hn hF
  rw [← ENNReal.mul_le_mul_iff_right
    (show (r ! : ℝ≥0∞) ≠ 0 by exact_mod_cast r.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
  refine hh.trans ?_
  rw [both,mul_add,mul_add,two_mul,mul_add]
  exact add_le_add (price hv hL hT hf hf' hx hp r m) (price hv hL hT hf hf' hx hq r m)

end Bulk.Hull
