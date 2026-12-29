module

public import Bulk.LagoonAway

/-! # Averaging the starting label of the marked chain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

def oneTag (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (o : Space) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (i : Fin n) (P : Vec Space n) :=
  disk L s o (P i) * (factors W P * wheel hv hL ht B F k i P P)

lemma tag_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (s : ℝ) (o : Space) (B : ℝ≥0∞) (hF : Measurable F) (k : ℕ) (i : Fin n) :
    Measurable (oneTag hv hL ht W s o B F k i) := by
  refine Measurable.mul (by fun_prop) (Measurable.mul (factors_meas hW) ?_)
  exact wheel_meas hv hL ht B hF k i measurable_id measurable_id

def sample (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (o : Space) (B : ℝ≥0∞) (F : Space → ℝ≥0∞)
    (k : ℕ) (P : Vec Space n) :=
  ∑ i, oneTag hv hL ht W s o B F k i P

lemma sample_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (s : ℝ) (o : Space) (B : ℝ≥0∞) (hF : Measurable F) (k n : ℕ) :
    Measurable (sample (n:=n) hv hL ht W s o B F k) :=
  Finset.measurable_sum _ (fun i _ => tag_meas hv hL ht hW s o B hF k i)

lemma tag_each (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (s : ℝ) (o : Space) (B : ℝ≥0∞) (hF : Measurable F) (k : ℕ) (i : Fin (n+1)) :
    (∫⁻ P, oneTag hv hL ht W s o B F k i P ∂Measure.pi fun _ => box L) =
    ∫⁻ p in cell L, ∫⁻ X : Vec Space n, oneTag hv hL ht W s o B F k 0 (put p X)
      ∂Measure.pi fun _ => box L := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  simp only [oneTag,factors_perm,wheel_rel,Function.comp_apply,swap_apply_right]
  exact Unfold.lintegral_pi_cons _ (tag_meas hv hL ht hW s o B hF k 0)

end Bulk.Lagoon
