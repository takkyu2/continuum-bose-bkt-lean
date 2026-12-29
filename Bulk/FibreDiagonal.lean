module

public import Bulk.FibreAM
public import Bulk.FibreFree

/-! # Separating the marked particle while conserving the total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux LoopBounds
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


def unit (L t : ℝ) (X Y : Fin (n+1) → Space) (u : Wind) :=
  ENNReal.ofReal (Bulk.heat t (Y 0-X 0 + period L u))

lemma one_particle (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (w : Wind)
    (X Y : Fin (n+1) → Space) :
    (slice L (loose hv hL ht r n) w).1 X Y =
      ∑' u : Wind, unit L (r*t) X Y u *
        (slice L (exactHeat hv hL ht n) (w-u)).1 (drop X) (drop Y) := by
  simp only [slice,loose]
  rw [← (Fin.consEquiv fun _ => Wind).tsum_eq,tsum_prod']
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  have he (p : Wind) : w-u = p ↔ w = u+p := by rw [sub_eq_iff_eq_add,add_comm]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,drop,Function.comp_def,addLift,
    Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_sub_right_comm,pick,he,mul_assoc,unit]
  rfl

def diagonal (v : Space → ℝ≥0∞) (L t r : ℝ) (p : Fin (n+1)) (X : Fin (n+1) → Space) :=
  pheat L (r*t) (X p - X 0) * sym v L t 0 (drop X) (drop X)

lemma expanded (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ)
    (w : Wind) (X : Fin (n+1) → Space) :
    plain (slice L (loose hv hL ht r n) w) X =
      ∑ p : Fin (n+1), ∑' u : Wind, ENNReal.ofReal (Bulk.heat (r*t) (X p-X 0 + period L u)) *
        sym v L t (w-u) (drop X) (drop (X ∘ swap 0 p)) := by
  rw [plain,← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [line,one_particle,← eq_sym hv hL ht,mul_sum,order_sum]
  refine sum_congr rfl fun π _ => ?_
  have he : drop (X ∘ Perm.decomposeFin.symm (p,π)) = drop (X ∘ swap 0 p) ∘ π := by
    funext i
    simp [drop]
  simp only [unit,he,Function.comp_apply,Perm.decomposeFin_symm_apply_zero]

lemma diag_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (w : Wind)
    (X : Fin (n+1) → Space) :
    2 * plain (slice L (loose hv hL ht r n) w) X ≤
      ∑ p, (diagonal v L t r p X + diagonal v L t r p (X ∘ swap 0 p)) := by
  rw [expanded,mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold diagonal
  rw [Function.comp_apply,Function.comp_apply,swap_apply_right,swap_apply_left,pheat_sub_comm _ _ (X 0),
    ← mul_add,pheat,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun u => by
    rw [mul_left_comm]
    exact mul_le_mul_right (sym_am hv hL ht _ _ _) _

end Bulk.Half.Fibre
