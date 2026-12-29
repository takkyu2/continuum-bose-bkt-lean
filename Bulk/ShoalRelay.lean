module

public import Bulk.ShoalMid
public import Bulk.ShoalLimit

/-! # Convolution of a free row with its two motion costs -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def relay (D t : ℝ) (b : ℝ≥0∞) (o p q y : Space) :=
  1 + b * (drift D t o p y + drift D t o y q)

lemma walk_meas (t : ℝ) (p : Space) : Measurable (walk t p) := by unfold walk; fun_prop

lemma relay_meas (D t : ℝ) (b : ℝ≥0∞) (o p q : Space) :
    Measurable (relay D t b o p q) := by unfold relay drift charge; fun_prop

lemma relay_avg (ht : 0 < t) (hD : 0 < D) (b : ℝ≥0∞) (o p q : Space) :
    (∫⁻ y, walk (spread t t) (center t t p q) y * relay D t b o p q y) ≤
      toll D (2*t) (2*b) o p q := by
  let M := charge D o p + charge D o q + 2 * ENNReal.ofReal (64*√t/D)
  let f := walk (spread t t) (center t t p q)
  have hm : Measurable f := walk_meas _ _
  have he (y) : f y * relay D t b o p q y =
      f y * (1 + b * M) + b * (2 * (f y * charge D o y)) := by
    unfold relay drift M;ring
  change (∫⁻ y, f y * _) ≤ _
  simp_rw [he]
  have hn : Measurable fun y => f y * charge D o y := hm.mul (charge_meas D o)
  rw [lintegral_add_left (hm.mul_const _),lintegral_mul_const _ hm,
      lintegral_const_mul _ (hn.const_mul 2),
      lintegral_const_mul _ hn,
      show (∫⁻ y, f y) = 1 from walk_int (spread_pos ht ht) _,one_mul,add_assoc,← mul_add]
  refine (add_le_add le_rfl (mul_le_mul_right (doubles ht hD o p q) b)).trans_eq ?_
  unfold toll;ring

lemma relay_walk (ht : 0 < t) (hD : 0 < D) (b : ℝ≥0∞) (o p q : Space) :
    (∫⁻ y, relay D t b o p q y * (walk t p y * walk t y q)) ≤
        toll D (2*t) (2*b) o p q * walk (2*t) p q := by
  simp_rw [split_walk ht ht, mul_comm (relay _ _ _ _ _ _ _),mul_assoc]
  rw [lintegral_const_mul' _ _ (walk_fin _ _ _),← two_mul t,mul_comm]
  exact mul_le_mul_left (relay_avg ht hD b o p q) _

end Bulk.Shoal
