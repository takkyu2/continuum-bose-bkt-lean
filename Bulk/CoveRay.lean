module

public import Bulk.CoveDiscount
public import Bulk.CoveImpact

/-! # The interaction removes a positive fraction of the free first moment at every mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

lemma pour_step (hh : 0 < h) (hs : 0 < s) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {f g : Field} (hf : Track f) (hg : ∀ a b y, g a b y + c * f a b y ≤ walk s a y)
    (p q y : Space) :
    pour h g p q y + c * pour h f p q y ≤ walk (h+s) p y := by
  have ht : Track (fun a b y => c * f a b y) := Measurable.const_mul hf _
  rw [add_comm,← pour_mul _ _ _ _ _ hc,← pour_add ht,← walk_join hh hs,pour]
  refine lintegral_mono fun a => mul_le_mul_right ?_ _
  refine le_trans (lintegral_mono fun b => mul_le_mul_right
    (show c * f a b y + g a b y ≤ walk s a y by rw [add_comm];exact hg _ _ _) (walk h q b)) ?_
  rw [lintegral_mul_const _ (by fun_prop),walk_int hh,one_mul]

theorem ray_cost (hv : IsRepulsive v) (hc : Cover v A) (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1)
    (j : ℕ) (p q y : Space) :
    ray v L h (cutoff hv hL) j p q y + ENNReal.ofReal (unitCost A) *
      (ENNReal.ofReal h * allHits v h j p q y) ≤ walk (((j+1:ℕ):ℝ)*h) p y := by
  induction j generalizing p q y with
  | zero =>
    rw [ray_zero v L hh]
    apply discount hv hc hL hh hh'
    simp [later]
  | succ j ih =>
    rw [ray_step hv L hh]
    apply discount hv hc hL hh hh'
    rw [shift hv hh,← mul_assoc (ENNReal.ofReal (unitCost A)),
      show ((j+1+1:ℕ):ℝ)*h = h + ((j+1:ℕ):ℝ)*h by push_cast; ring]
    exact pour_step hh (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (all_track hv _ _) (fun a b z => by rw [mul_assoc]; exact ih a b z) _ _ _

lemma mesh_loss (hv : IsRepulsive v) (hc : Cover v A) (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1)
    (j : ℕ) (p : Space) :
    (∫⁻ y, ray v L h (cutoff hv hL) j p y y) +
      ENNReal.ofReal (unitCost A) *
        (ENNReal.ofReal (((j+1:ℕ):ℝ)*h) * impact v (((j+1:ℕ):ℝ)*h)) ≤ 1 := by
  have hm : Measurable fun y => ENNReal.ofReal (unitCost A) *
      (ENNReal.ofReal h * allHits v h j p y y) :=
    Measurable.const_mul (Measurable.const_mul
      ((all_track hv h j).at_points measurable_const measurable_id measurable_id) _) _
  have he := lintegral_mono (μ:=volume) (fun y => ray_cost hv hc hL hh hh' j p y y)
  rw [walk_int (by positivity),lintegral_add_right _ hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    all_trace hv hh,← mul_assoc (ENNReal.ofReal h),mul_comm (ENNReal.ofReal h)] at he
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact he

end Bulk.Cove
