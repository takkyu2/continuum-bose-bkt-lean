module

public import Bulk.RouteRecords

/-! # Summing over the possible causes of a shortage -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


variable {U T S : Finset Point} {p : ℝ}

def part (p : ℝ) (U T : Finset Point) := if U ⊆ T then p^(T.card - U.card) else 0
def addFlags (S : Finset Point) (p : ℝ) (f : Finset Point → ℝ) (T : Finset Point) :=
  ∑ U ∈ S.powerset, part p U T * f U
def price (b j : ℕ) (p : ℝ) (U : Finset Point) := tabulate b j (part p U)

lemma part_nn (hp : 0 ≤ p) (U T : Finset Point) : 0 ≤ part p U T := by
  unfold part;split <;> positivity

lemma price_nn (hp : 0 ≤ p) (b j : ℕ) (U : Finset Point) : 0 ≤ price b j p U :=
  tabulate_nn (part_nn hp U) _ _

lemma tabulate_sum {A : Type*} (b j : ℕ) (s : Finset A)
    (f : A → Finset Point → ℝ) :
    tabulate b j (fun T => ∑ i ∈ s, f i T) = ∑ i ∈ s, tabulate b j (f i) := by
  unfold tabulate
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

lemma addFlags_eq (b j : ℕ) (p : ℝ) (f : Finset Point → ℝ) :
    tabulate b j (addFlags (region b j) p f) =
      ∑ U ∈ (region b j).powerset, price b j p U * f U := by
  unfold addFlags
  rw [tabulate_sum b j (region b j).powerset (fun U T => part p U T * f U)]
  simp only [price,tabulate,Finset.sum_mul]

lemma addFlags_exp (h : T ⊆ S) (p : ℝ) :
    addFlags S p (fun U => p^U.card) T = (2*p)^T.card := by
  unfold addFlags
  have hs : T.powerset ⊆ S.powerset := fun _ hu =>
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hu).trans h)
  rw [← Finset.sum_subset hs (fun U _ he => by
    rw [part,ite_eq_right (mt Finset.mem_powerset.mpr he),zero_mul])]
  have h1 (U) (hu : U ∈ T.powerset) : part p U T * p^U.card = p^T.card := by
    have hu' := Finset.mem_powerset.mp hu
    rw [part,ite_eq_left hu',← pow_add,Nat.sub_add_cancel (Finset.card_le_card hu')]
  rw [Finset.sum_congr rfl h1,Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,mul_pow]
  push_cast
  rfl

lemma price_small (hb : 1 ≤ b) (hp : 0 ≤ p) (h : (b:ℝ)^6 * (2*p) ≤ 1/8) (j : ℕ) :
    ∑ U ∈ (region b j).powerset, price b j p U * p^U.card ≤ vol b j / 4 := by
  rw [← addFlags_eq b j p (fun U => p^U.card)]
  exact (tabulate_mono fun _ hT => (addFlags_exp hT p).le).trans
    (tabulate_small hb (by positivity) h j)

end Bulk.Route
