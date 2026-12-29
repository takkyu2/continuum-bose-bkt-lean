module

public import Bulk.CurrentMean
public import Bulk.CurrentPool

/-! # The local inequality on the tilted canonical trace -/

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

lemma scaled (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Rule hv hL ht s u H) (hh : H ≠ 0) (hb : k*u ≤ 2*B)
    (W : Space → ℝ≥0∞) (o : Space) (P : Vec Space (n+1)) :
    k*u*sample hv hL ht W s o 0 (fun _ => 1) 0 P ≤
      (k*u*H)*weight v L t W P +
        (2*sample hv hL ht W s o B (fun _ => 1) k P +
        2*u*∑ r ∈ range (k+1), sample hv hL ht W s o 0 (outside L s o) r P) := by
  rw [sample_0,weight]
  simp_rw [sample_val]
  rw [← mul_sum,mul_left_comm (k*u)]
  refine (mul_le_mul_right (pooled hv hL ht h hh hb P o (starts L s o P)) _).trans_eq ?_
  ring

lemma integrated (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Rule hv hL ht s u H) (hh : H ≠ 0) (hb : k*u ≤ 2*B)
    (hW : Measurable W) (o : Space) (n : ℕ) :
    k*u*inspected hv hL ht W s o 0 (fun _ => 1) n 0 ≤
      (k*u*H)*total v L t W (n+1) +
        (2*inspected hv hL ht W s o B (fun _ => 1) n k +
        2*u*∑ r ∈ range (k+1), inspected hv hL ht W s o 0 (outside L s o) n r) := by
  have he := linear L
    (sample_meas hv hL ht hW s o 0 (F:=fun _ => 1) measurable_const 0 (n+1))
    (weight_meas hv hL ht hW (n+1))
    (sample_meas hv hL ht hW s o B (F:=fun _ => 1) measurable_const k (n+1))
    (G:=fun r => sample hv hL ht W s o 0 (outside L s o) r)
    (fun r => sample_meas hv hL ht hW s o 0 (outer_meas L s o) r (n+1))
    (range (k+1)) _ _ _ _ (scaled hv hL ht h hh hb W o)
  simpa only [mean_weight,inspected_eq hv hL ht hW s o _ (F:=fun _ => 1) measurable_const,
    inspected_eq hv hL ht hW s o _ (outer_meas L s o)] using he

end Bulk.Current
