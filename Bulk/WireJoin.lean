module

public import Bulk.WireEvent
public import Bulk.WireFrame

/-! # Two given outputs at a vertex have a common cycle with probability at least one half -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hit (π : Perm ι) (a i : ι) : ℝ := mark (π.SameCycle a i)

omit [Fintype ι] [DecidableEq ι] in
lemma hit_mem (π : Perm ι) (a i : ι) : 0 ≤ hit π a i ∧ hit π a i ≤ 1 :=
  ⟨mark_nn _,mark_le _⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma hit_self (π : Perm ι) (a : ι) : hit π a a = 1 :=
  mark_true (.rfl : π.SameCycle a a)

omit [Fintype ι] [DecidableEq ι] in
lemma hit_step (π : Perm ι) (a i : ι) : hit π a (π i) = hit π a i := by
  simp only [hit,Perm.sameCycle_apply_right]

lemma join_or (π : Perm ι) (a b : ι) :
    1 ≤ hit π a b + hit (swap a b * π) a b := by
  by_cases h : π.SameCycle a b
  · simp only [hit,mark_true h,le_add_iff_nonneg_right]
    exact mark_nn _
  let τ := swap a b * π
  have hh : hit π a b = 0 := mark_false h
  have ht : (∑ i, hit π a i * hit τ a (swap a b i)) =
      ∑ i, hit π a i * hit τ a i := by
    rw [← Equiv.sum_comp π (fun i => hit π a i * hit τ a (swap a b i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    change hit π a (π i) * hit τ a (τ i) = _
    rw [hit_step,hit_step]
  have he : ∑ i, (hit π a i * hit τ a i - hit π a i * hit τ a (swap a b i)) =
      hit π a a * hit τ a a - hit π a a * hit τ a (swap a b a) := by
    refine Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun i _ hia => ?_
    by_cases hib : i = b
    · simp [hib,hh]
    · simp [swap_apply_of_ne_of_ne hia hib]
  rw [Finset.sum_sub_distrib,ht,sub_self,hit_self,hit_self,swap_apply_left] at he
  change 1 ≤ hit π a b + hit τ a b
  linarith

theorem UniformAt.join_prob {V : Type*} {v : ι → V} {w : Perm ι → ℝ} (hw : UniformAt v w)
    (hu : UnitLaw w) {a b : ι} (h : v a = v b) :
    1/2 ≤ avg w (fun π => hit π a b) := by
  have he : frame w (swap a b) = w := funext (hw a b h)
  have ht := avg_frame w a b (fun π => hit π a b)
  rw [he] at ht
  have hl := hu.mono (fun π => join_or π a b)
  rw [hu.const,avg_add,← ht] at hl
  linarith

end Bulk.Wire
