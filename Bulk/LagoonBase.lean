module

public import Bulk.LagoonAway

/-! # Uniform mass of the short returns and the open continuation -/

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

lemma cost_base (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hu : 1 ≤ U) (hw : ∀ x, W x ≤ U) (hs : 0 < s) (o : Space) (hk : 0 < k)
    (B : ℝ≥0∞) (ho : AtMost v L t s W n K) (hU : U ≠ ∞)
    (hV : ∀ m, n ≤ m → m ≤ n+k → total v L t W m ≤ V) :
    inspected hv hL ht W s o B (fun _ => 1) (n+k) k ≤ U^(k+1) *
      (ENNReal.ofReal (64*s^3) * ((B+1) * turns L t k 0 0 * V) + 2*K) := by
  have hk' : 0 < (k:ℝ)*t := by positivity
  let z := (B+1) * turns L t k 0 0 * V
  have hd : Measurable (disk L s o) := inner_meas L s measurable_const measurable_id
  have hh := blur hv hL ht hW ho o hk'
  refine le_trans ?_ (mul_le_mul_right (add_le_add
    (mul_le_mul_left (volume_inner hL hs o) z) hh) _)
  rw [← lintegral_mul_const z hd,← lintegral_add_left (hd.mul_const z),
    ← lintegral_const_mul' _ _ (by finiteness : U^(k+1) ≠ ∞)]
  refine lintegral_mono fun p => ?_
  have he := peel hv hL ht hW (F:=fun _ => 1) measurable_const hu hw B n k p p hV
  have hz : turns L t k p p = turns L t k 0 0 := by simp [turns,hop_self]
  have hb : drive L t (fun y => (1:ℝ≥0∞) * den v L t W n y p) k p =
      (∫⁻ y in cell L, hop L (k*t) p y * den v L t W n y p) := by
    cases k with
    | zero => omega
    | succ k => simp only [drive,one_mul]
  rw [envelope,hz,hb] at he
  refine (mul_le_mul_right (mul_le_mul' (hw p) he) _).trans_eq ?_
  unfold z
  ring

end Bulk.Lagoon
