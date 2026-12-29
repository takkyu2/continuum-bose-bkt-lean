module

public import Bulk.BayPlane

/-! # Summing over all windings before extending the time interval -/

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
open RareArms Chessboard

def release (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin (n+1)) :=
  Half.relabel (swap 0 i) (wide hv hL ht 1 n)

lemma release_val (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin (n+1))
    (P Q : Vec Space (n+1)) :
    (release hv hL ht i).1 P Q = pheat L t (Q i-P i) *
      (Half.heat hv hL ht n).1 (rest i P) (rest i Q) := by
  simp only [release,relabel_val,wide_val,one_mul,Function.comp_apply,swap_apply_left,rest]

lemma release_ge (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin (n+1))
    (P Q : Vec Space (n+1)) :
    (Half.heat hv hL ht (n+1)).1 P Q ≤ (release hv hL ht i).1 P Q := by
  have he := heat_drop hv hL ht (P ∘ swap 0 i) (Q ∘ swap 0 i)
  rw [heat_perm hv hL ht (n+1) (swap 0 i)] at he
  rw [release,relabel_val,wide_val,one_mul]
  exact he

lemma separated (i : Fin (n+1)) (D : Type) (u : D) (Z : Vec D n) :
    rest i (put u Z ∘ swap 0 i) = Z ∧ (put u Z ∘ swap 0 i) i = u := by
  constructor
  · funext l; simp [rest,drop,put]
  · simp [put]

lemma release_sum (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin (n+1))
    (P Q : Vec Space (n+1)) :
    (release hv hL ht i).1 P Q =
      ∑' u : Fin (n+1) → Fin 3 → ℤ, planeFree v L t P (fun l => Q l + period L (u l)) i := by
  rw [release_val,heat_sum,pheat,← ENNReal.tsum_mul_right]
  conv_rhs => rw [← (Equiv.arrowCongr (swap 0 i) (Equiv.refl (Fin 3 → ℤ))).tsum_eq,
    ← (Fin.consEquiv fun _ => Fin 3 → ℤ).tsum_eq,tsum_prod']
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun Z => ?_
  let a := put u Z ∘ swap 0 i
  have he : rest i (fun l => Q l + period L (a l)) =
      fun l => rest i Q l + period L (Z l) := by
    funext l
    change rest i Q l + period L (rest i a l) = _
    rw [(separated i _ u Z).1]
  change _ = planeFree v L t P (fun l => Q l + period L (a l)) i
  rw [planeFree,he,show a i = u from (separated i _ u Z).2,walk,add_sub_right_comm]

end Bulk.Bay
