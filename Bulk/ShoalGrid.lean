module

public import Bulk.ShoalScan

/-! # Integrating the joint test for all selected labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma scan_row (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hL : 0 < L) (hD : 0 < D) (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j)
    (hi : Interior h I) (hk : 0 < k) (hs : L / k ≤ √(duration h j)) (o : Space)
    (P Q : Vec Space (n+1)) (i : Fin (n+1)) :
    let c := credit v A R (duration h j) h
    pathInt (energy v L (cutoff hv hL)) h j P Q (scan L D k o I c i) ≤
    (risk v A R (duration h j) h I.card + c * I.card * drift D (duration h j) o (P i) (Q i)) *
      (walk (duration h j) (P i) (Q i) * steps v L h (cutoff hv hL) j (rest i P) (rest i Q)) := by
  intro c
  let m := cutoff hv hL
  let W := fun Z : Vec (Fin j → Space) (n+1) =>
    pathWeight (energy v L m) h (consPath P Z) Q
  have hw : Measurable W := (measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp
    (measurable_consPath_right _)
  have hm : Measurable fun Z => W Z * tagged L k I c i (consPath P Z) :=
    hw.mul ((tagged_meas _ _ _ _ _).comp (measurable_consPath_right _))
  have hn : Measurable fun Z => W Z * mile I D o i (consPath P Z) :=
    hw.mul ((mile_meas _ _ _ _).comp (measurable_consPath_right _))
  rw [pathInt,add_mul]
  simp_rw [scan,mul_add (pathWeight _ _ _ _),mul_left_comm (pathWeight _ _ _ _) c]
  rw [lintegral_add_left hm,lintegral_const_mul _ hn,mul_assoc c,mul_assoc c]
  exact add_le_add (each_row hv hc hr hL hh hh' ht hi hk hs P Q i)
    (mul_le_mul_right (each_mile hv L hh hD hi m o P Q i) c)

lemma scan_grid (hv : IsRepulsive v) (hc : Cover v A) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (hL : 0 < L) (hD : 0 < D) (hh : 0 < h) (hh' : h ≤ 1) (ht : 1 ≤ duration h j)
    (hi : Interior h I) (hk : 0 < k) (hs : L / k ≤ √(duration h j)) (o : Space)
    (P Q : Vec Space (n+1)) (S : Finset (Fin (n+1))) (hS : 2*capacity L D k ≤ S.card) :
    let c := credit v A R (duration h j) h
    steps v L h (cutoff hv hL) j P Q * (S.card * returnFactor c I.card) ≤
      ∑ i ∈ S, (risk v A R (duration h j) h I.card + c * I.card * drift D (duration h j) o (P i) (Q i)) *
       (walk (duration h j) (P i) (Q i) * steps v L h (cutoff hv hL) j (rest i P) (rest i Q)) := by
  intro c
  haveI : NeZero k := ⟨hk.ne'⟩
  let m := cutoff hv hL
  have hm (i : Fin (n+1)) : Measurable fun Z : Vec (Fin j → Space) (n+1) =>
      pathWeight (energy v L m) h (consPath P Z) Q * scan L D k o I c i (consPath P Z) :=
    ((measurable_pathWeight (measurable_energy hv.measurable _ _) _ _ _).comp
      (measurable_consPath_right _)).mul ((scan_meas _ _ _ _ _ _ _).comp (measurable_consPath_right _))
  refine le_trans ?_ (sum_le_sum fun i _ => scan_row hv hc hr hL hD hh hh' ht hi hk hs o P Q i)
  rw [steps,← pathInt_const (measurable_energy hv.measurable L m) (energy_nonneg _ _ _) hh]
  unfold pathInt
  rw [← lintegral_finsetSum _ (fun i _ => hm i)]
  refine lintegral_mono fun Z => ?_
  rw [← mul_sum]
  exact mul_le_mul_right (scan_sum hL hD o S _ hS _ _) _

end Bulk.Shoal
