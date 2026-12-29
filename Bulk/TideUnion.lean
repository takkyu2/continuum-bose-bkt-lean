module

public import Bulk.TideEvent

/-! # Packing the union without losing separation across balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

abbrev zone (L R : ℝ) (O : Fin m → Space) := Dune.wells L (2*R) O

lemma zone_at (L R : ℝ) (O : Fin m → Space) (p : Space) :
    zone L R O p = ∑ j, indicator L R (O j) p := by
  simp [zone,Dune.wells,disk,indicator,apply_ite ENNReal.toReal]

lemma zone_le (h : Separated L R O) (hR : 0 < R) (p : Space) : zone L R O p ≤ 1 :=
  (zone_at _ _ _ _).le.trans (through h hR p)

lemma zone_one (h : Separated L R O) (hR : 0 < R) {i : Fin m}
    (hi : Inside L (2*R) (O i) p) : zone L R O p = 1 := by
  refine le_antisymm (zone_le h hR p) ?_
  unfold zone Dune.wells
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j => (disk L (2*R) (O j) p).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i))
  simp [disk,hi]

lemma volume (hL : 0 < L) (hR : 0 < R) (O : Fin m → Space) :
    Shore.vol L (zone L R O) ≤ m*(64*(2*R)^3) := by
  have he (p : Space) : ENNReal.ofReal (zone L R O p) = roots L R O p := by
    rw [zone_at,ENNReal.ofReal_sum_of_nonneg (by intro i _;unfold indicator;split <;>simp)]
    exact sum_congr rfl fun j _ => by unfold indicator disk;split <;>simp
  unfold Shore.vol
  simp_rw [he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (roots_volume hL hR O)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

lemma same (h : Separated L R O) (hR : 0 < R) {j i : Fin m}
    (hi : Inside L (2*R) (O i) p) (hj : Inside L (2*R) (O j) q)
    (hp : torusNorm L (q-p) < 2*R) : i = j := by
  have ha := Survive.torusNorm_add_le L (q-p) (p-O i)
  rw [sub_add_sub_cancel] at ha
  have hx : Inside L (4*R) (O i) q := by unfold Inside at *;linarith
  have hy := inside_mono hj (by linarith : 2*R ≤ 4*R)
  by_contra he
  have hh := sum_le_sum_of_subset (f:=fun j => disk L (4*R) (O j) q)
    (subset_univ ({i,j} : Finset (Fin m)))
  rw [sum_pair he,disk,disk,if_pos hx,if_pos hy] at hh
  have ht := hh.trans (h q)
  norm_num at ht

lemma packed (h : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R) (P : Vec Space n) :
    ∃ S : Finset (Fin n), (S.card:ℝ) = capacity L R b O P ∧
      ∀ i ∈ S, (∃ j, Inside L (2*R) (O j) (P i)) ∧
        ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (P l-P i) := by
  choose U hu hc using fun j => attain L R b (O j) P
  have hd : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint U := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun l hi hj =>
      hij (Cane.unique h hR (hu i l hi).1 (hu j l hj).1)
  refine ⟨univ.biUnion U,?_,?_⟩
  · rw [card_biUnion hd,Nat.cast_sum]
    exact sum_congr rfl fun j _ => hc j
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  refine ⟨⟨j,(hu j i hj).1⟩,?_⟩
  intro l hl hne
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hl
  by_contra! he
  have := same h hR (hu j i hj).1 (hu k l hk).1 (he.trans_le hb)
  subst k
  exact (not_lt_of_ge ((hu j i hj).2 l hk hne)) he

end Bulk.Tide
