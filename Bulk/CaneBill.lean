module

public import Bulk.CaneStep

/-! # Summing the cost when a nearby point remains at the last step -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

lemma flag_integral (hL : 0 < L) (hb : 0 < b) (R : ℝ) (K : ℝ≥0∞) (o : Space)
    (P : Vec Space n) :
    (∫⁻ q in cell L, flag L R b K o q P) ≤ K * ENNReal.ofReal (64*b^3) := by
  by_cases he : count L R o P ≤ K
  · have hi (q : Space) : flag L R b K o q P ≤
        ∑ i, disk L (2*R) o (P i) * disk L b (P i) q := by
      have hx (i) : disk L b q (P i) = disk L b (P i) q := by
        simp only [disk,Inside,Choice.torusNorm_sub_comm L (P i) q]
      simp only [flag,if_pos he,meetings,hx]
      exact min_le_right _ _
    refine le_trans (lintegral_mono hi) (le_trans ?_ (mul_le_mul_left he _))
    have hm (i : Fin n) : Measurable (fun q => disk L (2*R) o (P i) * disk L b (P i) q) :=
      by fun_prop
    rw [lintegral_finsetSum _ (fun i _ => hm i),count,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [lintegral_const_mul _ (show Measurable (fun q => disk L b (P i) q) by fun_prop)]
    exact mul_le_mul_right (volume_inner hL hb (P i)) _
  simp [flag,he]

def fee (L t b : ℝ) (K : ℝ≥0∞) :=
  ENNReal.ofReal scale * pheat L t 0 * (K * ENNReal.ofReal (64*b^3))

lemma flag_last (hL : 0 < L) (ht : 0 < t) (hb : 0 < b) (hR : 0 < R) (hr : 8*t ≤ R^2)
    (K : ℝ≥0∞) (o y : Space) (P : Vec Space n) :
    (∫⁻ q in cell L, hop L t q y * (disk L (2*R) o q * flag L R b K o q P)) ≤
      fee L t b K * influence L R o y := by
  have hm : Measurable (fun q => flag L R b K o q P) :=
    by
      unfold flag count meetings
      apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
      fun_prop
  rw [fee,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_right (flag_integral hL hb R K o P) _)
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun q => ?_
  by_cases hi : Inside L (2*R) o q
  · rw [disk,if_pos hi,one_mul]
    exact mul_le_mul_left (spread hL ht hR hr hi y) _
  simp [disk,hi]

lemma last (hL : 0 < L) (ht : 0 < t) (hb : 0 < b) (hR : 0 < R) (hr : 8*t ≤ R^2)
    (h : Separated L R O) (K : ℝ≥0∞) (P : Vec Space n) (y : Space) :
    (∫⁻ q in cell L, roots L R O q * hop L t q y * witness L R b K O q n P) ≤
      fee L t b K * cloud L R O y := by
  refine le_trans (b:=∫⁻ q in cell L, hop L t q y * witness L R b K O q n P)
    (lintegral_mono fun q => mul_le_mul_left (mul_le_of_le_one_left' (roots_le h hR q)) _) ?_
  have hm (j : Fin m) : Measurable (fun q => hop L t q y *
      (disk L (2*R) (O j) q * flag L R b K (O j) q P)) :=
    Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop)
      (by
        unfold flag count meetings
        apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
        fun_prop))
  simp only [witness,mul_sum]
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  refine le_trans ?_ (mul_le_mul_right (sum_influence L R O y) _)
  rw [mul_sum]
  exact sum_le_sum fun j _ => flag_last hL ht hb hR hr _ _ _ _

lemma screen (hL : 0 < L) (ht : 0 < t) (hb : 0 < b) (hR : 0 < R) (hr : 8*t ≤ R^2)
    (h : Separated L R O) (K : ℝ≥0∞) :
    Screen L t (roots L R O) (cloud L R O) (contact L R b O) (witness L R b K O)
      (ENNReal.ofReal (64*b^3)) (fee L t b K) :=
  ⟨roots_meas _ _ _,cloud_meas _ _ _,contact_meas _ _ _ _,witness_meas _ _ _ _ _,
   visit h hR b K,cover hR _ _,left hL hb hR h,right hL hb hR h,last hL ht hb hR hr h K⟩

end Bulk.Cane
