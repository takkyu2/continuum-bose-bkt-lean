module

public import Bulk.EwensLocal
public import Bulk.CutTest

/-! # Charging the change from local sampling to sampling the entire box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open Half (pick reverseScore)

def total (π : Perm ι) := Half.score (fun _ : ι => ()) hit π

omit [DecidableEq ι] in
lemma total_nn (π : Perm ι) : 0 ≤ total π :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Half.pick_nn _ _ _) (hit_mem _ _ _).1

lemma sum_hits (π : Perm ι) (i : ι) :
    ∑ j, hit π i j = ((orbit π i).card:ℝ) := by
  have he (j : ι) : hit π i j = if j ∈ orbit π i then (1:ℝ) else 0 := by
    by_cases h : j ∈ orbit π i
    · rw [hit,mark_true ((BoseGas2D.Gas.Tag.mem _ _ _).mp h),ite_eq_left h]
    rw [hit,mark_false (mt (BoseGas2D.Gas.Tag.mem _ _ _).mpr h),ite_eq_right h]
  simp_rw [he]
  simp

lemma total_eq (π : Perm (Fin (n+1))) : total π = Half.fullProbe (fun t => t) π := by
  unfold total Half.score Half.fullProbe
  refine sum_congr rfl fun i _ => ?_
  rw [everywhere]
  simp only [flat,← mul_sum,sum_hits,Fintype.card_fin,div_eq_inv_mul]

lemma price (u : ι → V) (π : Perm ι) :
    2 * Half.score u hit π ≤ Fintype.card ι + Fintype.card V + net u hit π := by
  have h (i j : ι) : pick u i j * hit π i j + pick u i j * hit (π * swap i j) i j =
      pick u i j + if i = j then pick u i i else 0 := by
    by_cases he : i = j
    · subst j
      simp
    rw [hit,hit,Half.toggle π he,mark_not,ite_eq_right he]
    ring
  have h1 : Half.score u hit π + reverseScore u hit π =
      Fintype.card ι + ∑ i, pick u i i := by
    unfold Half.score reverseScore
    simp only [← sum_add_distrib,h]
    simp [sum_add_distrib,Half.pick_sum]
  rw [net]
  linarith only [h1,Half.diag u]

def weight (J : Type) [Fintype J] := (Fintype.card J:ℝ)^2

omit [Fintype V] in
lemma spread [Nonempty ι] (u : ι → V) {F : RelationTest J} (hF : Bounded F)
    (π : Perm ι) (hc : 0 < c) :
    Fintype.card ι * expectation (flat ι) F π ≤ pool u (observe F π) +
      Fintype.card ι * (weight J * c) + weight J / c * (Half.score u hit π - total π) := by
  have h1 (i : ι) :
      expectation (flat ι) F π ≤ avg (iid J (pick u i)) (observe F π) +
        weight J * c + weight J / c * variance u π i := by
    have hv : 0 ≤ variance u π i := sum_nonneg fun _ _ => sq_nonneg _
    refine (hybrid hF (flat_unit _) (pick_unit u i) (θ:=c+variance u π i/c) (by positivity) (bound_portion u π i hc)).trans_eq ?_
    change expectation (pick u i) F π + weight J * (c + variance u π i / c) =
      expectation (pick u i) F π + weight J * c + _
    ring
  have hs := sum_le_sum (s:=univ) fun i _ => h1 i
  rw [sum_add_distrib,← mul_sum,gap,sum_add_distrib] at hs
  simpa only [pool,total,sum_const,nsmul_eq_mul,card_univ] using hs

end Bulk.Ewens
