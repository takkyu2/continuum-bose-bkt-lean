module

public import Bulk.ShoalStretch

/-! # Summing the release estimate with a local displacement test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

abbrev shiftAt (L : ℝ) (Q : Vec Space n) (u : Fin n → Fin 3 → ℤ) (i : Fin n) :=
  Q i + period L (u i)

lemma shifted_row (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hl : √t ≤ L)
    (hD : 0 < D) (hs : √t ≤ s) {P Q : Vec Space (n+1)} (i : Fin (n+1))
    (hp : ‖P i-o‖ ≤ s) (hq : ‖Q i-o‖ ≤ s) (b : ℝ≥0∞) :
    (∑' u, toll D t b o (P i) (shiftAt L Q u i) *
      planeFree v L t P (shiftAt L Q u) i) ≤
    (1 + b * ENNReal.ofReal (stretch*s/D)) * (release hv hL ht i).1 P Q := by
  rw [release_val,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_left (toll_total ht hl hD hs hp hq b) _)
  rw [heat_sum,← ENNReal.tsum_mul_right]
  conv_lhs => rw [← (Equiv.arrowCongr (swap 0 i) (Equiv.refl (Fin 3 → ℤ))).tsum_eq,
    ← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod']
  refine le_of_eq (tsum_congr fun u => ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun Z => ?_
  let g := put u Z ∘ swap 0 i
  have he : Bay.rest i (shiftAt L Q g) =
      fun l => Bay.rest i Q l + period L (Z l) := by
    funext l
    change Bay.rest i Q l + period L (Bay.rest i g l) = _
    rw [(separated i _ u Z).1]
  change toll D t b o (P i) (shiftAt L Q g i) * planeFree v L t P (shiftAt L Q g) i = _
  rw [planeFree,he,show shiftAt L Q g i = Q i + period L u by
    unfold shiftAt;rw [show g i = u from (separated i _ u Z).2],mul_assoc]

lemma shifted (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hl : √t ≤ L)
    (hD : 0 < D) (hs : √t ≤ s) {P Q : Vec Space (n+1)} {S : Finset (Fin (n+1))}
    (hp : ∀ i ∈ S, ‖P i-o‖ ≤ s) (hq : ∀ i ∈ S, ‖Q i-o‖ ≤ s)
    (h : Savings v L D t a b o S) :
    ENNReal.ofReal (1+a) * (S.card * (Half.heat hv hL ht (n+1)).1 P Q) ≤
    (1 + ENNReal.ofReal b * ENNReal.ofReal (stretch*s/D)) *
      ∑ i ∈ S, (release hv hL ht i).1 P Q := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun i hi => shifted_row hv hL ht hl hD hs i
    (hp i hi) (hq i hi) _)
  rw [heat_sum,← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun u => h P (shiftAt L Q u)

end Bulk.Shoal
