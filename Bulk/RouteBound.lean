module

public import Bulk.RouteAverage

/-! # An invariant sum controls the longest actual permutation cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open scoped ENNReal

def Calibrated (b m : ℕ) := ∃ J a p q K, Net.Plan b J a p q K ∧ m = 2^(6*J)

theorem calibrated : ∃ b m, Calibrated b m := by
  obtain ⟨b,J,a,p,q,K,h⟩ := Net.parameters
  exact ⟨b,_,J,a,p,q,K,h,rfl⟩

lemma Calibrated.bpos (h : Calibrated b m) : 24 ≤ b := by
  obtain ⟨_,_,_,_,_,h,_⟩ := h
  exact h.budget.wide.size

lemma Calibrated.mpos (h : Calibrated b m) : 0 < m := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  positivity

def deficit (b m j : ℕ) (X : ι → Point) (c : ι → Paint) :=
  ∑ z ∈ descend b j 0, mark (z ∉ leaves b (adopted b m X c) j 0)

omit [DecidableEq ι] in
lemma deficit_nn (b m j : ℕ) (X : ι → Point) (c : ι → Paint) :
    0 ≤ deficit b m j X c := Finset.sum_nonneg fun _ _ => mark_nn _

omit [DecidableEq ι] in
lemma deficit_eq (b m j : ℕ) (X : ι → Point) (c : ι → Paint) :
    deficit b m j X c + size b m j X c = vol b j := by
  let L := leaves b (adopted b m X c) j 0
  have he : (∑ z ∈ descend b j 0, mark (z ∈ L)) = (L.card:ℝ) := by
    have h1 : L ⊆ descend b j 0 := leaves_in _ _ _ _
    have hh := Finset.sum_filter (s := descend b j 0) (· ∈ L) (fun _ => (1:ℝ))
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h1,Finset.sum_const,
      nsmul_eq_mul,mul_one] at hh
    rw [hh]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ L <;> simp [hz]
  change (∑ z ∈ descend b j 0, mark (z ∉ L)) + (L.card:ℝ) = _
  simp_rw [mark_not]
  rw [Finset.sum_sub_distrib,he,sub_add_cancel,Finset.sum_const,nsmul_eq_mul,mul_one,cast_size]

lemma Calibrated.point [Nonempty ι] (h : Calibrated b m)
    (j : ℕ) (X : ι → Point) (t : State ι) :
    3 * (m:ℝ) * vol b j ≤ power t.1 (send X t.2) (receive X t.1 t.2) +
      4*m * deficit b m j X t.2 := by
  obtain ⟨J,a,p,q,K,h,rfl⟩ := h
  have ht := route_bound h j X t.1 t.2
  have hl := congrArg (fun v => ((2^(6*J):ℕ):ℝ) * v) (deficit_eq b (2^(6*J)) j X t.2)
  have hv := size_pos h.budget.bpos j
  linarith only [ht,hl,mul_nonneg (Nat.cast_nonneg (2^(6*J)) : (0:ℝ) ≤ _) hv.le]

theorem Calibrated.bound [Nonempty ι] (h : Calibrated b m)
    (j : ℕ) {X : ι → Point} {u : State ι → ℝ≥0∞} (hu : Symmetric X u) :
    (∑ t, u t) * ENNReal.ofReal (3 * (m:ℝ) * vol b j) ≤
      (∑ t, u t * ENNReal.ofReal (longest t.1)) +
      ∑ t, u t * ENNReal.ofReal (4*m * deficit b m j X t.2) := by
  rw [← power_sum hu,← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h.point j X t) |>.trans ENNReal.ofReal_add_le) _

end Bulk.Route
