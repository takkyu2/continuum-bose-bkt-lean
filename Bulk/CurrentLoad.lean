module

public import Bulk.CurrentIntegral

/-! # Bounds for all truncated excursions in the local estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

def loadAt (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (n : ℕ) (o : Space) :=
  inspected hv hL ht W s o 0 (fun _ => 1) n 0

lemma atMost_of_load (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hW : Measurable W) (hw : ∀ p, 1 ≤ W p)
    (h : ∀ o, loadAt hv hL ht W s n o ≤ K) : AtMost v L t s W n K := by
  intro o
  refine le_trans ?_ (h o)
  rw [loadAt,inspected_zero hv hL ht hW]
  exact lintegral_mono fun p => mul_le_mul_right
    (le_trans (one_mul _).ge (mul_le_mul_left (hw p) _)) _

lemma flight_zero (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hW : Measurable W) (hs : 0 < s) (o : Space) (n : ℕ) :
    inspected hv hL ht W s o 0 (outside L s o) n 0 = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← lintegral_zero (μ:=box L)]
  refine lintegral_mono fun p => ?_
  rw [chain_nil hv hL ht hW,disk,outside]
  by_cases hi : Inside L s o p
  · have he : Inside L (2*s) o p := by unfold Inside at hi ⊢; linarith
    simp [he]
  simp [hi]

lemma away_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hu : 1 ≤ U) (hw : ∀ x, W x ≤ U) (hU : U ≠ ∞) (hs : 0 < s)
    (o : Space) (hk : k ≤ n) (hr : 16*√(k*t) ≤ ε*s)
    (ho : ∀ j < n, AtMost v L t s W j K) :
    (∑ r ∈ range (k+1), inspected hv hL ht W s o 0 (outside L s o) n r) ≤
      k * (U^(k+1)*ENNReal.ofReal ε*(2*K)) := by
  rw [sum_range_succ',flight_zero hv hL ht hW hs,add_zero]
  refine le_trans (sum_le_sum (g:=fun _ => U^(k+1)*ENNReal.ofReal ε*(2*K))
    (fun r h => ?_)) (by rw [sum_const,card_range,nsmul_eq_mul])
  have hrk := mem_range.mp h
  have hle : 16 * √(((r+1:ℕ):ℝ)*t) ≤ ε*s := le_trans (by gcongr;omega) hr
  obtain ⟨m,hm⟩ : ∃ m, n = m+(r+1) := ⟨n-(r+1),by omega⟩
  have he := cost_away hv hL ht hW hu hw hs o (Nat.succ_pos r) hle (ho m (by omega)) hU
  rw [← hm] at he
  refine he.trans ?_
  exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_right₀ hu (by omega)) _) _

end Bulk.Current
