module

public import Bulk.BayProduct

/-! # The accumulated deficit over dyadic multiples of one block -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open RareArms Chessboard

variable {S' : Finset (Fin (n+1))} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}

lemma Gain.double (h : Gain hv hL ht S' a) (ha : 0 ≤ a) :
    Gain hv hL (show 0 < 2*t by positivity) S' (2*a) := by
  intro P Q
  simp only [← heat_join hv hL ht,← release_join hv hL ht,Chessboard.mul_apply]
  have hm (i : Fin (n+1)) : Measurable (fun Z =>
      (release hv hL ht i).1 P Z * (release hv hL ht i).1 Z Q) :=
    ((release hv hL ht i).measurable_comp measurable_const measurable_id).mul
      ((release hv hL ht i).measurable_comp measurable_id measurable_const)
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_finsetSum _ (fun i _ => hm i)]
  exact lintegral_mono fun Z => double_sum S'
    (fun i => (release hv hL ht i).1 P Z) (fun i => (release hv hL ht i).1 Z Q)
    _ _ (fun i => release_ge hv hL ht i P Z) (fun i => release_ge hv hL ht i Z Q)
    ha (h P Z) (h Z Q)

lemma Gain.power (h : Gain hv hL ht S' a) (ha : 0 ≤ a) (m : ℕ) :
    Gain hv hL (show 0 < 2^m*t by positivity) S' (2^m*a) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hd := ih.double (by positivity)
    simpa only [pow_succ',mul_assoc] using hd

lemma Gain.mono (h : Gain hv hL ht S' a) (hle : b ≤ a) : Gain hv hL ht S' b :=
  fun P Q => (mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hle)) _).trans (h P Q)

end Bulk.Bay
