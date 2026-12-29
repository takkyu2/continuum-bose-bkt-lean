module

public import Bulk.CaneCloud

/-! # The two root marginals of a geometric contact -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

def contact (L R b : ℝ) (O : Fin m → Space) (p q : Space) :=
  disk L b p q * roots L R O q

lemma contact_meas (L R b : ℝ) (O : Fin m → Space) :
    Measurable (fun z : Space × Space => contact L R b O z.1 z.2) := by
  unfold contact;fun_prop

lemma left (hL : 0 < L) (hb : 0 < b) (hR : 0 < R) (h : Separated L R O) (p : Space) :
    (∫⁻ q in cell L, roots L R O q * contact L R b O q p) ≤
      ENNReal.ofReal (64*b^3) * cloud L R O p := by
  refine le_trans ?_ (mul_le_mul' (volume_inner hL hb p) (cover hR _ O p))
  rw [← lintegral_mul_const _ (show Measurable (fun q => disk L b p q) by fun_prop)]
  refine lintegral_mono fun q => ?_
  have he : disk L b q p = disk L b p q := by simp only [disk,Inside,Choice.torusNorm_sub_comm L p q]
  rw [contact,he]
  exact mul_le_of_le_one_left' (roots_le h hR q)

lemma right (hL : 0 < L) (hb : 0 < b) (hR : 0 < R) (h : Separated L R O) (q : Space) :
    (∫⁻ p in cell L, roots L R O q * contact L R b O q p) ≤
      ENNReal.ofReal (64*b^3) * cloud L R O q := by
  refine le_trans ?_ (mul_le_mul' (volume_inner hL hb q) (cover hR _ O q))
  rw [← lintegral_mul_const _ (show Measurable (fun p => disk L b q p) by fun_prop)]
  refine lintegral_mono fun p => ?_
  rw [contact,mul_comm (disk _ _ _ _)]
  exact le_trans (mul_le_mul_right (mul_le_of_le_one_left' (roots_le h hR p)) _)
    (le_of_eq (mul_comm _ _))

end Bulk.Cane
