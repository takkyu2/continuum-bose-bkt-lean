module

public import Bulk.LagoonSmooth

/-! # The two diagonal contributions to an integrated open chain -/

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

variable {G : Space → Space → ℝ≥0∞}

lemma smooth_self (hL : 0 < L) (ht : 0 < t) (ho : Bounded L s F K) (o : Space) :
    (∫⁻ p in cell L, disk L s o p * ∫⁻ y in cell L, hop L t p y * F p) ≤ K := by
  refine le_trans (le_of_eq ?_) (ho o)
  refine lintegral_congr fun p => ?_
  rw [lintegral_mul_const _ (by fun_prop),lintegral_hop hL ht,one_mul]

lemma blend (hL : 0 < L) (ht : 0 < t) (hF : Measurable F) (ho : Bounded L s F K)
    (o : Space) (hG : ∀ p y, G p y ≤ F y + F p) :
    (∫⁻ p in cell L, disk L s o p * ∫⁻ y in cell L, hop L t p y * G p y) ≤ 2*K := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (smooth hL ht hF ho o) (smooth_self hL ht ho o))
  have hm : Measurable fun p => disk L s o p * ∫⁻ y in cell L, hop L t p y * F y := by
    refine Measurable.mul (by fun_prop) ?_
    apply Measurable.lintegral_prod_right
    fun_prop
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun p => ?_
  rw [← mul_add,← lintegral_add_left (show Measurable (fun y => hop L t p y * F y)
    by fun_prop)]
  refine mul_le_mul_right (lintegral_mono fun y => ?_) _
  rw [← mul_add]
  exact mul_le_mul_right (hG p y) _

def AtMost (v : Space → ℝ≥0∞) (L t s : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) (M : ℝ≥0∞) :=
  Bounded L s (fun p => den v L t W n p p) M

lemma blur (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (ho : AtMost v L t s W n K) (o : Space) (hD : 0 < D) :
    (∫⁻ p in cell L, disk L s o p * ∫⁻ y in cell L, hop L D p y * den v L t W n y p) ≤ 2*K :=
  blend hL hD (F:=fun p => den v L t W n p p) (G:=fun p y => den v L t W n y p)
    (den_meas hv hL ht hW n measurable_id measurable_id) ho o
    (fun p y => den_am hv hL ht hW n y p)

end Bulk.Lagoon
