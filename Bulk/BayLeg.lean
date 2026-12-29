module

public import Bulk.BayPaths

/-! # Integrating the distinguished label in a fixed configuration of other paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open Cut
variable {J : ℕ}

def tagged (L : ℝ) (k : ℕ) (I : Finset (Fin j)) (c : ℝ≥0∞) (i : Fin n) (W : Paths n j) :=
  1 + load L k I i W * c

lemma tagged_meas (L : ℝ) (k : ℕ) (I : Finset (Fin j)) (c : ℝ≥0∞) (i : Fin n) :
    Measurable (tagged L k I c i) := measurable_const.add ((load_meas _ _ _ _).mul_const c)

lemma inner_gain (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j) (hi : Interior h I)
    (hk : 0 < k) (hs : L / k ≤ √(duration h j))
    (p q : Space) (W : Paths n j) :
    armIntegral h p q (fun w => keep v L h (cutoff hv hL) W w *
      tagged L k I (credit v A R (duration h j) h) 0 (put w W)) ≤
        risk v A R (duration h j) h I.card * walk (duration h j) p q := by
  let U (r : Fin j) (y : Space) :=
    field v L (cutoff hv hL) (put y (atTime W r.succ)) 0
  have ha (i : Fin j) : Access v (duration h j) (U i) (shadow L k W i) :=
    access hv hL (zero_lt_one.trans_le ht) hk hs _
  simp_rw [tagged,load_put]
  refine bridge_gain hv hc hr hh hh' ht hi ha p q ?_
  intro w
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,Fin.sum_univ_succ]
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (field_nonneg _ _ _ _ _)) (by linarith)

lemma leg_integral (hv : IsRepulsive v) (L h : ℝ) (m k : ℕ) (I : Finset (Fin j)) (c : ℝ≥0∞)
    (p q : Space) (W : Paths n j) (Q : Vec Space n) :
    (∫⁻ F : Fin j → Space,
      pathWeight (energy v L m) h (put (put p F) W) (put q Q) *
        tagged L k I c 0 (put (put p F) W)) =
      pathWeight (energy v L m) h W Q * armIntegral h p q
        (fun w => keep v L h m W w * tagged L k I c 0 (put w W)) := by
  have hm : Measurable fun w => keep v L h m W w * tagged L k I c 0 (put w W) :=
    (keep_meas hv L h m W).mul ((tagged_meas L k I c 0).comp (put_meas measurable_id measurable_const))
  rw [arm_eq h p q hm,← lintegral_const_mul]
  · refine lintegral_congr fun F => ?_
    simp only [keep_split,mul_assoc]
    rfl
  exact (Unfold.measurable_legKernel_heat h (measurable_consPoint p _) measurable_const).mul
    (hm.comp (measurable_consPoint p _))

end Bulk.Bay
