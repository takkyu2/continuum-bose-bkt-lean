module

public import Bulk.RivuletContact

/-! # Uniform bound for averaging the centre with the free heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

lemma mix_bound (hR : 0 < R) (o : Space) {F : Space → ℝ≥0∞}
    (hF : Measurable F) (hb : Bounded L (4*R) F K) :
    (∫⁻ p in cell L, mix L R o p * F p) ≤ K := by
  have hm (p : Space) : Measurable fun z => walk (R^2) 0 z * disk L (4*R) (o-z) p := by fun_prop
  simp only [mix,← lintegral_mul_const _ (hm _)]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [mul_assoc,lintegral_const_mul' _ _ (walk_fin _ _ _)]
  refine (lintegral_mono fun z => mul_le_mul_right (hb (o-z)) _).trans_eq ?_
  rw [lintegral_mul_const _ (by fun_prop),walk_int (pow_pos hR 2),one_mul]

def visit (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) (p : Space) :=
  ∫⁻ z in cell L, hop L (2*t) p z * den v L t W n z p

lemma extra_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (hw : ∀ x, W x ≤ 1) (hR : 0 < R) (o : Space)
    (ho : AtMost v L t (4*R) W n K) (hV : total v L t W (n+1) ≤ V) :
    extra L t R W o (n+1) (lifted v L t) ≤
      ENNReal.ofReal (64*(4*R)^3) * (pheat L (2*t) 0 * V) + 2*K := by
  let c := pheat L (2*t) 0 * V
  let F := fun p => c + visit v L t W n p
  have hm : Measurable F := by
    refine measurable_const.add ?_
    unfold visit
    apply Measurable.lintegral_prod_right
    exact Measurable.mul (by fun_prop)
      (den_meas hv hL ht hW n measurable_snd measurable_fst)
  rw [extra_eq hv hL ht hW]
  refine le_trans (lintegral_mono ?_) (mix_bound hR o hm ?_)
  · intro p
    refine mul_le_mul_right ((mul_le_of_le_one_left' (hw p)).trans ?_) _
    rw [contact_eq hv hL ht hW]
    exact add_le_add (mul_le_mul_right hV _)
      (lintegral_mono fun z => mul_le_mul_left (mul_le_of_le_one_left' (hw z)) _)
  intro y
  unfold F
  simp_rw [mul_add]
  have hd : Measurable (disk L (4*R) y) := inner_meas _ _ measurable_const measurable_id
  rw [lintegral_add_left (hd.mul_const c),lintegral_mul_const _ hd]
  exact add_le_add (mul_le_mul_left (volume_inner hL (by positivity) y) c)
    (blur hv hL ht hW ho y (by positivity))

end Bulk.Rivulet
