module

public import Bulk.CoveLaw
public import Bulk.CoveFree

/-! # Linearity and propagation for the consecutive-pair integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

variable {f g : Space → ℝ≥0∞}

lemma send_mono (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (p : Space)
    (h : ∀ y, f y ≤ g y) :
    send hv hL ht p f ≤ send hv hL ht p g :=
  lintegral_mono fun _ => lintegral_mono fun _ => mul_le_mul_right (h _) _

lemma send_add (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (p : Space) (hf : Measurable f) (g : Space → ℝ≥0∞) :
    send hv hL ht p (fun u => f u + g u) = send hv hL ht p f + send hv hL ht p g := by
  have hm (z : Space) : Measurable fun u => couple hv hL ht p z u * f u := by fun_prop
  have hn : Measurable fun z => ∫⁻ u in cell L, couple hv hL ht p z u * f u := by
    apply Measurable.lintegral_prod_right
    fun_prop
  simp only [send,mul_add,lintegral_add_left (hm _),lintegral_add_left hn]

lemma send_mul (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (p : Space) (hf : Measurable f) (c : ℝ≥0∞) :
    send hv hL ht p (fun u => f u * c) = send hv hL ht p f * c := by
  have hm (z : Space) : Measurable fun u => couple hv hL ht p z u * f u := by fun_prop
  have hn : Measurable fun z => ∫⁻ u in cell L, couple hv hL ht p z u * f u := by
    apply Measurable.lintegral_prod_right
    fun_prop
  simp only [send,← mul_assoc,lintegral_mul_const _ (hm _),lintegral_mul_const _ hn]

lemma send_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (p : Space)
    (F : ℕ → Space → ℝ≥0∞) (hF : ∀ j, Measurable (F j)) (j : ℕ) :
    send hv hL ht p (fun u => ∑ i ∈ range j, F i u) =
      ∑ i ∈ range j, send hv hL ht p (F i) := by
  induction j with
  | zero => simp [send]
  | succ j ih =>
    simp_rw [sum_range_succ,add_comm _ (F j _)]
    rw [send_add hv hL ht p (hF j),ih,add_comm]

end Bulk.Cove
