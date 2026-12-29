module

public import Bulk.CoveLater

/-! # Shifting each insertion by one time step -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

variable {f g : Field}

lemma pour_add (hf : Track f) (h : ℝ) (p q y : Space) (g : Field) :
    pour h (fun a b z => f a b z + g a b z) p q y = pour h f p q y + pour h g p q y := by
  have hh (a : Space) : Measurable fun b => walk h q b * f a b y :=
    Measurable.mul (by fun_prop) (hf.at_points measurable_const measurable_id measurable_const)
  have ha : Measurable fun a => walk h p a * ∫⁻ b, walk h q b * f a b y := by
    refine Measurable.mul (by fun_prop) ?_
    apply Measurable.lintegral_prod_right
    exact Measurable.mul (by fun_prop) (hf.at_points (by fun_prop) (by fun_prop) measurable_const)
  simp only [pour,mul_add,lintegral_add_left (hh _),lintegral_add_left ha]

lemma pour_mul (h : ℝ) (p q y : Space) (f : Field) (hc : c ≠ ∞) :
    pour h (fun a b z => c * f a b z) p q y = c * pour h f p q y := by
  unfold pour
  simp_rw [mul_left_comm (walk _ _ _) c,lintegral_const_mul' _ _ hc,
    mul_left_comm (walk _ _ _) c,lintegral_const_mul' _ _ hc]

lemma pour_sum (h : ℝ) (p q y : Space) (F : ℕ → Field) (hf : ∀ i, Track (F i)) (j : ℕ) :
    pour h (fun a b z => ∑ i ∈ range j, F i a b z) p q y =
      ∑ i ∈ range j, pour h (F i) p q y := by
  induction j with
  | zero => simp [pour]
  | succ j ih =>
    simp_rw [sum_range_succ,add_comm _ (F j _ _ _)]
    rw [pour_add (hf j),ih,add_comm]

lemma shift (hv : IsRepulsive v) (hh : 0 < h) (j : ℕ) (p q y : Space) :
    later v h (j+1) p q y = pour h (allHits v h j) p q y := by
  unfold allHits
  rw [later,sum_range_succ',pour_add (hit_track hv _)]
  unfold later
  rw [pour_sum h p q y (fun i => pour (((i+1:ℕ):ℝ)*h) (hit v (((j-i:ℕ):ℝ)*h)))
    (fun i => (hit_track hv _).pour _) j,add_comm]
  refine congrArg₂ (·+·) (by simp) (sum_congr rfl fun i hi => ?_)
  rw [pour_join (hit_track hv _) hh (by positivity),Nat.succ_sub_succ_eq_sub,
    show ((i+1+1:ℕ):ℝ)*h = h + ((i+1:ℕ):ℝ)*h by push_cast; ring]

end Bulk.Cove
