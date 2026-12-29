module

public import Bulk.ReefSingle
public import Bulk.ReefConvex

/-! # A simultaneous estimate along a full path of configurations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

def toll (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (S : Finset (Fin n)) (W : Paths n j) :=
  h * ∑ r, retained v L m S (atTime W r)

lemma toll_mono (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m : ℕ) (W : Paths n j)
    (hSU : S ⊆ U) :
    toll v L h m U W ≤ toll v L h m S W :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun _ _ => retained_mono _ _ _ _ hSU)) hh.le

lemma toll_count (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m : ℕ)
    (S : Finset (Fin (n+1))) (W : Paths (n+1) j) :
    ∑ i ∈ S, (toll v L h m ∅ W - toll v L h m {i} W) ≤
      2*(toll v L h m ∅ W - toll v L h m S W) := by
  simp only [toll,← mul_sub,← sum_sub_distrib,retained_empty,field_identity]
  rw [← mul_sum,sum_comm,mul_left_comm (2:ℝ),mul_sum (a:=(2:ℝ))]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => count_cost _ _ _ _ _) hh.le

def discount (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (S : Finset (Fin n)) (W : Paths n j) :=
  ENNReal.ofReal (Real.exp (-toll v L h m S W))

lemma discount_count (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (m : ℕ)
    (S : Finset (Fin (n+1))) (W : Paths (n+1) j) :
    (∑ i ∈ S, discount v L h m {i} W) + 2*discount v L h m ∅ W ≤
      S.card * discount v L h m ∅ W + 2*discount v L h m S W := by
  have hm {C D : Finset (Fin (n+1))} (h : C ⊆ D) := toll_mono v L hh m W h
  have he := exponent S (-toll v L h m ∅ W)
    (sub_nonneg.mpr (hm (empty_subset S))) (fun i _ => sub_nonneg.mpr (hm (empty_subset {i})))
    (fun i hi => sub_le_sub_left (hm (singleton_subset_iff.mpr hi)) _)
    (toll_count v L hh m S W)
  have ha (x y : ℝ) : -x + (x-y) = -y := by ring
  simpa only [discount,ha] using he

end Bulk.Reef
