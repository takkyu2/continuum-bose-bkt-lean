module

public import Bulk.SievePrice

/-! # Points whose ancestor meets a previously used leaf -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}

def cluster (b j k : ℕ) (x : Point) :=
  (region b j).filter fun z => ∃ y, z ∈ descend b k y ∧ x ∈ descend b k y

def zone (b j k : ℕ) (S : Finset Point) := S.biUnion (cluster b j k)

lemma cluster_le (b j k : ℕ) (x : Point) :
    ((cluster b j k x).card:ℝ) ≤ vol b k := by
  rcases (cluster b j k x).eq_empty_or_nonempty with h|⟨z,h⟩
  · rw [h,Finset.card_empty,Nat.cast_zero];unfold vol;positivity
  obtain ⟨_,y,_,hx⟩ := Finset.mem_filter.mp h
  rw [← cast_size b k y]
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨_,c,hc,he⟩ := Finset.mem_filter.mp ha
  rwa [descend_unique hx he]

lemma zone_le (b j k : ℕ) (S : Finset Point) :
    ((zone b j k S).card:ℝ) ≤ S.card * vol b k := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le (s := S) (t := cluster b j k))) ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => cluster_le _ _ _ _

lemma in_zone {z : Point} (hz : z ∈ region b j)
    (hT : T ∈ records b j k z) (h : ¬ Disjoint T S) :
    z ∈ zone b j k S := by
  obtain ⟨_,y,hy,_,_,_,hs⟩ := Finset.mem_filter.mp hT
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.mem_biUnion.mpr ⟨x,hx',Finset.mem_filter.mpr ⟨hz,y,hy,hs hx⟩⟩

lemma repeat_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hT : T ⊆ region b j) (S : Finset Point) :
    addFlags (region b j) p (fun U => p^(S ∪ U).card) T ≤
      p^S.card * (2:ℝ)^T.card := by
  rw [show (2:ℝ)^T.card = (2*1:ℝ)^T.card by rw [mul_one],← addFlags_exp hT 1]
  unfold addFlags
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U _ => ?_
  by_cases hu : U ⊆ T
  · simp only [part,ite_eq_left hu,one_pow,mul_one]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hp hp')).trans
      (pow_le_pow_of_le_one hp hp' (Finset.card_le_card Finset.subset_union_left))
  · simp [part,hu]

lemma fresh_eq (p : ℝ) (hT : T ⊆ region b j) (h : Disjoint T S) :
    addFlags (region b j) p (fun U => p^(S ∪ U).card) T = p^S.card * (2*p)^T.card := by
  rw [← addFlags_exp hT p]
  unfold addFlags
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hu : U ⊆ T
  · dsimp only
    rw [Finset.card_union_of_disjoint (h.mono_left hu).symm,pow_add,mul_left_comm]
  · simp [part,hu]

end Bulk.Sieve
