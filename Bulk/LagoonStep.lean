module

public import Bulk.LagoonOut

/-! # One step of the weighted open-chain inequality -/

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

lemma advance (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (B : ℝ≥0∞) (hF : Measurable F) (n k : ℕ) (p q : Space) :
    chain hv hL ht W B F (n+1) (k+1) p q ≤
      (B + F q) * hop L t p q * total v L t W (n+1) +
      ∫⁻ z in cell L, W z * hop L t p z * chain hv hL ht W B F n k z q := by
  let c := (B+F q) * hop L t p q
  have hm : Measurable fun P : Vec Space (n+1) => factors W P * symHeat v L t P P := by
    refine Measurable.mul (factors_meas hW) ?_
    exact phys_meas hv hL ht (n:=n+1) measurable_id measurable_id
  change _ ≤ c * total _ _ _ _ _ + _
  rw [← out_all hv hL ht hW B hF, total, mul_left_comm c,
    ← mul_add,← lintegral_const_mul c hm,← lintegral_add_left (hm.const_mul c)]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  refine le_trans (mul_le_mul_right (next_bound hv hL ht B F k P p q) (factors W P)) ?_
  rw [mul_add,mul_sum,mul_left_comm (factors _ _) c]
  exact le_rfl

end Bulk.Lagoon
