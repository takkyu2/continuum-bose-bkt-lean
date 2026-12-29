module

public import Bulk.InletLimit
public import Bulk.CurrentMixture

/-! # Identifying the marked trace at time zero -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inlet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Estuary
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

def mark (W D : Space → ℝ≥0∞) (P : Vec Space n) := factors W P * Current.probe D P

lemma mark_meas (hW : Measurable W) {D : Space → ℝ≥0∞} (hd : Measurable D) (n : ℕ) :
    Measurable (mark (n:=n) W D) :=
  (factors_meas hW).mul (Finset.measurable_sum _ fun i _ => hd.comp (measurable_pi_apply i))

lemma plain (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W) (n : ℕ) :
    trace L n (factors W) (lifted v L t) = total v L t W n := by
  rw [trace_eq _ (factors_meas hW) (lifted_meas hv hL ht _)]
  have he (P : Vec Space n) :
      ∑ π : Perm (Fin n), wrap L (lifted v L t) P (P ∘ π) = symHeat v L t P P :=
    heat_bose hv hL ht P P
  simp_rw [he];rfl

lemma local_mark (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (R : ℝ) (o : Space) (n : ℕ) :
    trace L (n+1) (mark W (disk L R o)) (lifted v L t) = Current.loadAt hv hL ht W R n o := by
  have hd : Measurable (disk L R o) := inner_meas _ _ measurable_const measurable_id
  rw [trace_eq _ (mark_meas hW hd _) (lifted_meas hv hL ht _),Current.loadAt,
    ← inspected_eq hv hL ht hW _ _ _ measurable_const]
  congr 1
  funext P
  have he : ∑ π : Perm (Fin (n+1)), wrap L (lifted v L t) P (P ∘ π) = symHeat v L t P P :=
    heat_bose hv hL ht P P
  rw [he,← Current.probe_disk,mark,Current.weight];ring

lemma factors_le (hw : ∀ p, W p ≤ 1) (P : Vec Space n) : factors W P ≤ 1 := by
  simpa [factors] using (prod_le_prod' (s:=univ) fun i _ => hw (P i))

lemma mark_le (hw : ∀ p, W p ≤ 1) (L R : ℝ) (o : Space) (P : Vec Space n) :
    mark W (disk L R o) P ≤ n := by
  refine le_trans (mul_le_of_le_one_left' (factors_le hw P)) ?_
  have he (i : Fin n) : disk L R o (P i) ≤ 1 := by unfold disk;split <;> simp
  simpa [Current.probe] using sum_le_sum (s:=univ) fun i _ => he i

end Bulk.Inlet
