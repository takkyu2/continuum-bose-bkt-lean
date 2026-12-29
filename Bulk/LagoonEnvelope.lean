module

public import Bulk.LagoonDrive

/-! # Unfolding one convolution against an arbitrary terminal function -/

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

def envelope (L t : ℝ) (U B K : ℝ≥0∞) (F : Space → ℝ≥0∞) (k : ℕ) (p q : Space) :=
  U^k * (B * turns L t k p q * K + drive L t F k p)

lemma drive_meas (L t : ℝ) (hF : Measurable F) (k : ℕ) :
    Measurable (drive L t F k) := by
  cases k with
  | zero => exact hF
  | succ k =>
    simp only [drive]
    apply Measurable.lintegral_prod_right
    fun_prop

lemma shift_cost (hL : 0 < L) (ht : 0 < t) (hF : Measurable F) (k : ℕ) (p q : Space)
    (U B K : ℝ≥0∞) :
    (∫⁻ z in cell L, U * hop L t p z * envelope L t U B K F k z q) =
      U^(k+1) * (B * (∫⁻ z in cell L, hop L t p z * turns L t k z q) * K +
        drive L t F (k+1) p) := by
  have hm : Measurable fun z => hop L t p z * turns L t k z q := by unfold turns;fun_prop
  have hn : Measurable fun z => hop L t p z * drive L t F k z :=
    Measurable.mul (by fun_prop) (drive_meas L t hF k)
  have he (z) : U * hop L t p z * envelope L t U B K F k z q =
      U^(k+1) * (B * (hop L t p z * turns L t k z q) * K + hop L t p z * drive L t F k z) := by
    unfold envelope;ring
  simp_rw [he]
  have hb := (hm.const_mul B).mul_const K
  have he' : Measurable fun z => B * (hop L t p z * turns L t k z q) * K +
      hop L t p z * drive L t F k z := hb.add hn
  rw [lintegral_const_mul _ he',lintegral_add_left hb,
      lintegral_mul_const _ (hm.const_mul B),lintegral_const_mul _ hm,drive_step hL ht hF]

end Bulk.Lagoon
