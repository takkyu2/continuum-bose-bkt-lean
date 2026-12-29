module

public import Bulk.ReedPay

/-! # Disjoint sets of possible roots and their common outer field -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cane
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Inlet
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {i : Fin n} {O : Fin m → Space} {U V B K H : ℝ≥0∞}

def Separated (L R : ℝ) (O : Fin m → Space) : Prop :=
  ∀ p : Space, (∑ j, disk L (4*R) (O j) p) ≤ 1

def roots (L R : ℝ) (O : Fin m → Space) (p : Space) :=
  ∑ j, disk L (2*R) (O j) p

lemma inside_mono (h : Inside L a o p) (he : a ≤ b) : Inside L b o p :=
  lt_of_lt_of_le h he

lemma disk_mono (he : a ≤ b) (L : ℝ) (o p : Space) :
    disk L a o p ≤ disk L b o p := by
  by_cases hi : Inside L a o p
  · simp [disk,hi,inside_mono hi he]
  simp [disk,hi]

lemma roots_le (h : Separated L R O) (hR : 0 < R) (p : Space) : roots L R O p ≤ 1 :=
  (sum_le_sum (s:=univ) (fun j _ => disk_mono (by linarith : 2*R ≤ 4*R) L (O j) p)).trans (h p)

lemma unique (h : Separated L R O) (hR : 0 < R) {j i : Fin m}
    (hi : Inside L (2*R) (O i) p) (hj : Inside L (2*R) (O j) p) : i = j := by
  by_contra he
  have hh := sum_le_sum_of_subset (f:=fun j => disk L (2*R) (O j) p)
    (subset_univ ({i,j} : Finset (Fin m)))
  rw [sum_pair he,disk,disk,if_pos hi,if_pos hj] at hh
  have ht := hh.trans (roots_le h hR p)
  norm_num at ht

@[fun_prop] lemma roots_meas (L R : ℝ) (O : Fin m → Space) :
    Measurable (roots L R O) := by unfold roots;fun_prop

lemma roots_volume (hL : 0 < L) (hR : 0 < R) (O : Fin m → Space) :
    (∫⁻ q in cell L, roots L R O q) ≤ ENNReal.ofReal (m*(64*(2*R)^3)) := by
  unfold roots
  rw [lintegral_finsetSum _ (fun j _ => show Measurable (fun q => disk L (2*R) (O j) q) by fun_prop)]
  exact le_trans (sum_le_sum (fun j _ => volume_inner hL (by positivity) (O j))) (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ m),ENNReal.ofReal_natCast])

end Bulk.Cane
