module

public import Bulk.LagoonStep
public import Bulk.LagoonDen
public import Bulk.LagoonEnvelope

/-! # Integrated bound for a marked prefix in the tilted trace -/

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

lemma env_next (hL : 0 < L) (ht : 0 < t) (hF : Measurable F) (hu : 1 ≤ U)
    (B K : ℝ≥0∞) (k : ℕ) (p q : Space) :
    B * hop L t p q * K + (∫⁻ z in cell L, U * hop L t p z * envelope L t U B K F k z q) ≤
      envelope L t U B K F (k+1) p q := by
  rw [shift_cost hL ht hF,envelope,turns_step hL ht,mul_add B,add_mul,add_assoc]
  conv_rhs => rw [mul_add]
  refine add_le_add ?_ le_rfl
  simpa only [one_mul] using mul_le_mul_left (one_le_pow₀ (n:=k+1) hu) (B*hop L t p q*K)

lemma peel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hF : Measurable F) (hu : 1 ≤ U) (hw : ∀ x, W x ≤ U) (B : ℝ≥0∞)
    (n k : ℕ) (p q : Space) (hK : ∀ m, n ≤ m → m ≤ n+k → total v L t W m ≤ K) :
    chain hv hL ht W B F (n+k) k p q ≤
      envelope L t U (B+F q) K (fun z => F z * den v L t W n z q) k p q := by
  have hm : Measurable fun z => F z * den v L t W n z q :=
    hF.mul (den_meas hv hL ht hW n measurable_id measurable_const)
  induction k generalizing p with
  | zero =>
    simp only [Nat.add_zero,chain_nil hv hL ht hW,envelope,pow_zero,turns,range_zero,sum_empty,
      mul_zero,zero_mul,zero_add,one_mul,drive,le_refl]
  | succ k ih =>
    rw [← Nat.add_assoc]
    refine (advance hv hL ht hW B hF _ _ _ _).trans (le_trans ?_
      (env_next hL ht hm hu (B+F q) K k p q))
    exact add_le_add (mul_le_mul_right (hK _ (by omega) (by omega)) _)
      (lintegral_mono fun z => mul_le_mul' (mul_le_mul_left (hw z) _)
        (ih z (fun m ha hb => hK m ha (by omega))))

end Bulk.Lagoon
