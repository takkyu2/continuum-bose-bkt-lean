module

public import Bulk.BayRelabel

/-! # Summing the one-label estimates before passing to the continuum -/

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

def returnFactor (c : ℝ≥0∞) (b : ℕ) := 1 + c*b*ENNReal.ofReal (1/2)

lemma sum_tags (L : ℝ) (k : ℕ) [NeZero k] (I : Finset (Fin j)) (c : ℝ≥0∞)
    (S : Finset (Fin n)) (W : Paths n j) (hS : 2*k^3 ≤ S.card) :
    (S.card:ℝ≥0∞) * returnFactor c I.card ≤ ∑ i ∈ S, tagged L k I c i W := by
  have he : 2*ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hm : (I.card:ℝ≥0∞) * (S.card * ENNReal.ofReal (1/2)) ≤ ∑ i ∈ S, load L k I i W := by
    simp only [load]
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun r _ => ?_
    refine (mul_le_mul_left (flag_sum L k S (atTime W r.succ) hS) _).trans_eq ?_
    rw [mul_right_comm,he,one_mul]
  simp only [tagged,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul]
  refine le_trans ?_ (add_le_add (le_refl (S.card:ℝ≥0∞)) (mul_le_mul_left hm c))
  unfold returnFactor
  exact le_of_eq (by ring)

lemma avg_grid (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hL : 0 < L) (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j) (hi : Interior h I)
    (hk : 0 < k) (hs : L / k ≤ √(duration h j)) (P Q : Vec Space (n+1))
    (S : Finset (Fin (n+1))) (hS : 2*k^3 ≤ S.card) :
    steps v L h (cutoff hv hL) j P Q * (S.card * returnFactor (credit v A R (duration h j) h) I.card) ≤
      risk v A R (duration h j) h I.card * ∑ i ∈ S, walk (duration h j) (P i) (Q i) *
        steps v L h (cutoff hv hL) j (rest i P) (rest i Q) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  let m := cutoff hv hL
  let c := credit v A R (duration h j) h
  have hm (i : Fin (n+1)) : Measurable fun Z : Vec (Fin j → Space) (n+1) =>
      pathWeight (energy v L m) h (consPath P Z) Q * tagged L k I c i (consPath P Z) :=
    ((measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp
      (measurable_consPath_right _)).mul ((tagged_meas _ _ _ _ _).comp (measurable_consPath_right _))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun i _ => each_row hv hc hr hL hh hh' ht hi hk hs P Q i)
  rw [steps,← pathInt_const (measurable_energy hv.measurable L m) (energy_nonneg _ _ _) hh]
  unfold pathInt
  rw [← lintegral_finsetSum _ (fun i _ => hm i)]
  refine lintegral_mono fun Z => ?_
  rw [← mul_sum]
  exact mul_le_mul_right (sum_tags _ _ _ _ _ _ hS) _

end Bulk.Bay
