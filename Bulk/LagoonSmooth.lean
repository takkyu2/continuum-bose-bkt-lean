module

public import Bulk.LagoonDisk

/-! # Bounding a blurred local occupation by the largest translated occupation -/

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

def Bounded (L s : ℝ) (G : Space → ℝ≥0∞) (M : ℝ≥0∞) :=
  ∀ o, (∫⁻ p in cell L, disk L s o p * G p) ≤ M

lemma smooth (hL : 0 < L) (ht : 0 < t) (hF : Measurable F) (ho : Bounded L s F K)
    (o : Space) :
    (∫⁻ p in cell L, disk L s o p * ∫⁻ y in cell L, hop L t p y * F y) ≤ K := by
  have hm (p) : Measurable fun y => hop L t p y * F y := by fun_prop
  simp_rw [← lintegral_const_mul _ (hm _),← mul_assoc]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [lintegral_mul_const _ ((show ∀ y, Measurable (fun p => disk L s o p * hop L t p y)
    from fun y => by fun_prop) _),inner_shift hL s t]
  simp_rw [← lintegral_mul_const _ ((show ∀ y, Measurable (fun z =>
    ENNReal.ofReal (Bulk.heat t z) * disk L s (o-z) y) from fun y => by fun_prop) _)]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (fun z => mul_le_mul_right (ho (o-z)) _)).trans_eq ?_
  rw [lintegral_mul_const _ (by fun_prop),lintegral_heat ht,one_mul]

end Bulk.Lagoon
