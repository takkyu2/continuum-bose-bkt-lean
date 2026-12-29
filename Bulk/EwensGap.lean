module

public import Bulk.EwensHybrid
public import Bulk.CutBalance

/-! # Exact variance identity for the cycle proportions of a spatial class -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι]
    [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open Half (pick pick_col pick_sum pick_nn score)

def flat (ι : Type) [Fintype ι] (_ : ι) : ℝ := (Fintype.card ι : ℝ)⁻¹

lemma flat_unit (ι : Type) [Fintype ι] [Nonempty ι] : UnitLaw (flat ι) := by
  refine ⟨fun _ => by unfold flat;positivity,?_⟩
  simp [flat]

lemma everywhere (i : ι) : pick (fun _ : ι => ()) i = flat ι := by
  funext j
  simp [pick,flat]

lemma same_row (u : ι → V) {i j : ι} (h : u i = u j) : pick u i = pick u j := by
  funext a; simp [pick,h]

lemma row_sum (u : ι → V) (f : ι → ℝ) :
    ∑ i, avg (pick u i) f = ∑ i, f i := by
  unfold avg
  rw [sum_comm]
  simp_rw [← sum_mul,pick_col,one_mul]

lemma row_sq (u : ι → V) (f : ι → ℝ) :
    ∑ i, (avg (pick u i) f)^2 = ∑ i, f i * avg (pick u i) f := by
  rw [← row_sum u (fun i => f i * avg (pick u i) f)]
  refine sum_congr rfl fun i _ => ?_
  rw [sq,← avg_right]
  exact sum_congr rfl fun j _ => by
    by_cases h : u i = u j
    · rw [same_row u h]
    simp [pick,h]

lemma row_hits (u : ι → V) (π : Perm ι) :
    ∑ i, ∑ C : Finset ι, (portion π (pick u i) C)^2 = score u hit π := by
  rw [sum_comm]
  unfold portion chance
  simp_rw [row_sq]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (orbit π i) (mem_univ _)
    (fun C _ h => by rw [mark_false (Ne.symm h),zero_mul]),mark_true rfl,one_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [hit,same,show (orbit π i = orbit π j) = (orbit π j = orbit π i) from propext eq_comm]

def variance (u : ι → V) (π : Perm ι) (i : ι) :=
  ∑ C : Finset ι, (portion π (flat ι) C - portion π (pick u i) C)^2

lemma gap_one (u : ι → V) (π : Perm ι) (C : Finset ι) :
    ∑ i, (portion π (flat ι) C - portion π (pick u i) C)^2 =
    ∑ i, ((portion π (pick u i) C)^2 - (portion π (flat ι) C)^2) := by
  let A := portion π (flat ι) C
  let B (i : ι) := portion π (pick u i) C
  have h : ∑ i, B i = ∑ _ : ι, A := by
    unfold A B portion chance
    conv_rhs => arg 2;ext i;rw [← everywhere i]
    rw [row_sum,row_sum]
  change ∑ i, (A-B i)^2 = ∑ i, ((B i)^2-A^2)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,nsmul_eq_mul]
  ring

lemma gap (u : ι → V) (π : Perm ι) :
    ∑ i, variance u π i = score u hit π - score (fun _ : ι => ()) hit π := by
  rw [← row_hits,← row_hits,← sum_sub_distrib]
  simp only [variance,everywhere,← sum_sub_distrib]
  rw [sum_comm,sum_comm (f:=fun i C => (portion π (pick u i) C)^2 - (portion π (flat ι) C)^2)]
  exact sum_congr rfl fun C _ => gap_one u π C

lemma bound_portion (u : ι → V) (π : Perm ι) (i : ι) (hc : 0 < c) (C : Finset ι) :
    |portion π (flat ι) C - portion π (pick u i) C| ≤ c + variance u π i / c := by
  have he : (portion π (flat ι) C - portion π (pick u i) C)^2 ≤ variance u π i :=
    single_le_sum (f:=fun x => (portion π (flat ι) x - portion π (pick u i) x)^2)
      (fun _ _ => sq_nonneg _) (mem_univ C)
  rw [← sub_le_iff_le_add',le_div_iff₀ hc]
  nlinarith [sq_nonneg (|portion π (flat ι) C - portion π (pick u i) C| - c),
    sq_abs (portion π (flat ι) C - portion π (pick u i) C)]

end Bulk.Ewens
