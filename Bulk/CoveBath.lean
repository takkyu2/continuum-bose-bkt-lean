module

public import Bulk.CoveWalk

/-! # Independent translations of two particles in the covering space -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

abbrev Field := Space → Space → Space → ℝ≥0∞

def Track (f : Field) := Measurable fun p : Space × Space × Space => f p.1 p.2.1 p.2.2

lemma Track.at_points {f : Field} (hf : Track f) {Ω : Type} [MeasurableSpace Ω]
    {a b c : Ω → Space} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun w => f (a w) (b w) (c w) := Measurable.comp hf (ha.prodMk (hb.prodMk hc))

def pour (s : ℝ) (f : Field) : Field :=
  fun p q y => ∫⁻ a, walk s p a * ∫⁻ b, walk s q b * f a b y

variable {f g : Field}

lemma Track.pour (hf : Track f) (s : ℝ) : Track (Cove.pour s f) := by
  unfold Track Cove.pour
  apply Measurable.lintegral_prod_right
  refine Measurable.mul (by fun_prop) ?_
  apply Measurable.lintegral_prod_right
  exact Measurable.mul (by fun_prop) (hf.at_points (by fun_prop) (by fun_prop) (by fun_prop))

lemma walk_fin (t : ℝ) (x y : Space) : walk t x y ≠ ∞ := ENNReal.ofReal_ne_top

lemma pour_join (hf : Track f) (hs : 0 < s) (ht : 0 < t) (p q y : Space) :
    pour s (pour t f) p q y = pour (s+t) f p q y := by
  have h (s : ℝ) (p q : Space) (f : Field) (hf : Track f) :
      pour s f p q y = ∫⁻ w : Space × Space, (walk s p w.1 * walk s q w.2) * f w.1 w.2 y
        ∂volume.prod volume := by
    rw [lintegral_prod _ (by
      apply Measurable.aemeasurable
      exact Measurable.mul (by fun_prop) (hf.at_points (by fun_prop) (by fun_prop) measurable_const))]
    refine lintegral_congr fun a => ?_
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ (walk_fin _ _ _)]
  rw [h _ _ _ _ (hf.pour _),h _ _ _ _ hf]
  simp_rw [h t _ _ f hf]
  simp_rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (walk_fin _ _ _) (walk_fin _ _ _))]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun w => ?_
    simp_rw [← mul_assoc]
    rw [lintegral_mul_const _ (by fun_prop)]
    congr 1
    simp_rw [mul_assoc]
    have hg (a b c d : ℝ≥0∞) : a * (b * (c*d)) = (a*c)*(b*d) := by ring
    simp_rw [hg]
    rw [lintegral_prod _ (by fun_prop)]
    simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (walk_fin _ _ _) (walk_fin _ _ _)),walk_join hs ht]
    rw [lintegral_mul_const _ (by fun_prop),walk_join hs ht]
  exact (Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop)
    (hf.at_points (by fun_prop) (by fun_prop) measurable_const))).aemeasurable

end Bulk.Cove
