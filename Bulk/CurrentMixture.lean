module

public import Bulk.CurrentPlan

/-! # Averaging the density estimate over an arbitrary distribution of centers -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

def probe (G : Space → ℝ≥0∞) (P : Vec Space n) := ∑ i, G (P i)

lemma probe_disk (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (W : Space → ℝ≥0∞) (s : ℝ) (o : Space) (P : Vec Space n) :
    probe (disk L s o) P * weight v L t W P =
      sample hv hL ht W s o 0 (fun _ => 1) 0 P := by
  rw [sample_0,weight,mul_left_comm]
  simp [starts,probe,disk,← sum_filter]

lemma mixture {ν : Measure Space} [IsFiniteMeasure ν]
    (h : ∀ x, F x ≤ ∫⁻ z, disk L s z x ∂ν)
    (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hW : Measurable W) (n : ℕ) (hU : ∀ o, loadAt hv hL ht W s n o ≤ U) :
    mean L (fun P : Vec Space (n+1) => probe F P * weight v L t W P) ≤ ν Set.univ * U := by
  let X := Vec Space (n+1)
  let μ := Measure.pi fun _ : Fin (n+1) => box L
  have hm : Measurable (fun y : X × Space =>
      probe (disk L s y.2) y.1 * weight v L t W y.1) :=
    Measurable.mul (Finset.measurable_sum _ (fun i _ =>
      inner_meas L s measurable_snd ((measurable_pi_apply i).comp measurable_fst)))
      ((weight_meas hv hL ht hW _).comp measurable_fst)
  have hx (P : X) : probe F P * weight v L t W P ≤
      ∫⁻ z, probe (disk L s z) P * weight v L t W P ∂ν := by
    have h₁ (i : Fin (n+1)) : Measurable fun z => disk L s z (P i) := by fun_prop
    unfold probe
    rw [lintegral_mul_const _ (Finset.measurable_sum _ (fun i _ => h₁ i)),
      lintegral_finsetSum _ (fun i _ => h₁ i)]
    exact mul_le_mul_left (sum_le_sum fun i _ => h _) _
  refine (mul_le_mul_right (lintegral_mono (μ:=μ) hx) ((n+1)! : ℝ≥0∞)⁻¹).trans ?_
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by
        exact_mod_cast (n+1).factorial_ne_zero)),mul_comm (ν _),← lintegral_const U]
  refine lintegral_mono fun o => le_trans ?_ (hU o)
  simp_rw [probe_disk hv hL ht]
  exact le_of_eq (inspected_eq hv hL ht hW s o 0 measurable_const n 0)

end Bulk.Current
