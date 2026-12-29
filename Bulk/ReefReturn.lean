module

public import Bulk.ReefStrip

/-! # An inequality between physical coefficients, with the opening gain retained -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}

theorem coefficients (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ (d L T : ℝ) (n k : ℕ), 0 < d → d ≤ 1 → 0 < L → 0 < T →
    √(1/T) ≤ L → 32 ≤ d*(1/T)*√(1/T) → 1 ≤ k * (d*(1/T)) → d*L^3 ≤ ((n+k+1:ℕ):ℝ) →
    let z := fun m => (partitionFunction v L T m 0).re
    (1+b) * (z (n+k+1) * (((n+k+1:ℕ):ℝ)/L^3)) ≤
      2*(∑ i ∈ range k, Cove.rate L T i 0 0 * z (n+k-i)) +
        z (n+1) * ((n+1:ℝ)/L^3) := by
  obtain ⟨b,hb,hb',hh⟩ := bulk_gain hv hi
  refine ⟨b,hb,hb',?_⟩
  intro d L T n k hd hd' hL hT hs ht hk hn z
  have hv' := hh hL (one_div_pos.mpr hT) hd hd' hs ht hk hn
  have he := volume_cancel hL (n+k) ((trace_gain hv hL hT (n+k) k b hv').trans
    (trace_bound hv hL hT n k))
  rw [strip_val hv hL hT] at he
  have hz : ∀ i, 0 < z i := Tag.partition_pos hv hL hT
  have hp : 0 ≤ ∑ i ∈ range k, Cove.rate L T i 0 0 * z (n+k-i) :=
    sum_nonneg fun i _ => mul_nonneg (rate_nn hT _ i _ _) (hz _).le
  have hu := hz (n+1)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (hz _).le,
    ENNReal.ofReal_add (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (hz _).le]
  exact he

end Bulk.Reef
