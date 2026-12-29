module

public import Bulk.HalfMarked
public import Bulk.HalfCross

/-! # A Gaussian displacement estimate with a loss tending to one -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal
namespace Bulk.Half
open LoopBounds

variable {t η L : ℝ}

def cost (η : ℝ) := (1+η) ^ (3/2:ℝ) * Real.exp (η/4)

lemma cost_pos (hη : 0 < η) : 0 < cost η := by unfold cost; positivity

lemma shift_bound (ht : 0 < t) (hη : 0 < η) {w : Space} (hw : ‖w‖ ≤ η * Real.sqrt t)
    (z : Space) :
    Bulk.heat t z ≤ cost η * Bulk.heat ((1+η)*t) (z+w) := by
  have h : ‖z+w‖ ^ 2 ≤ (1+η) * (‖z‖^2 + η*t) := by
    have hi := (norm_add_le z w).trans (add_le_add le_rfl hw)
    have ha := pow_le_pow_left₀ (norm_nonneg _) hi 2
    have he := mul_nonneg hη.le (sq_nonneg (‖z‖-Real.sqrt t))
    rw [show (‖z‖-Real.sqrt t)^2 = ‖z‖^2 - 2*‖z‖*Real.sqrt t + t by
      rw [sub_sq,Real.sq_sqrt ht.le]] at he
    rw [add_sq,mul_pow,Real.sq_sqrt ht.le] at ha
    linarith
  have hb : -‖z‖^2 / (4*t) ≤ η/4 + -‖z+w‖^2 / (4*((1+η)*t)) := by
    field_simp
    linarith
  unfold Bulk.heat cost
  calc
    _ ≤ (4 * Real.pi * t) ^ (-(3/2:ℝ)) *
        (Real.exp (η/4) * Real.exp (-‖z+w‖^2 / (4*((1+η)*t)))) := by
      rw [← Real.exp_add]
      gcongr
    _ = _ := by
      rw [show 4 * Real.pi * ((1+η)*t) = (1+η)*(4*Real.pi*t) by ring,
        Real.mul_rpow (x:=1+η) (by positivity) (by positivity),
        Real.rpow_neg (show 0 ≤ 1+η by positivity)]
      have hh : 0 < (1+η) ^ (3/2:ℝ) := by positivity
      field_simp

lemma cell_shift (L : ℝ) (ht : 0 < t) (hη : 0 < η) {y z : Space}
    (hw : ‖y-z‖ ≤ η*Real.sqrt t) (x : Space) :
    pheat L t (x-y) ≤ ENNReal.ofReal (cost η) * pheat L ((1+η)*t) (x-z) := by
  rw [pheat,pheat,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.ofReal_mul (cost_pos hη).le]
  have h := shift_bound ht hη hw (x-y+period L u)
  rw [show x-y+period L u+(y-z) = x-z+period L u by abel] at h
  exact ENNReal.ofReal_le_ofReal h

variable {v : Space → ℝ≥0∞} {n : ℕ}

def markedHeat (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ)
    (i : Fin (n+1)) := relabel (swap 0 i) (wide hv hL ht r n)

lemma marked_star (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (i : Fin (n+1)) :
    star (markedHeat hv hL ht r i) = markedHeat hv hL ht r i := by
  change relabel (swap 0 i) (star (wide hv hL ht r n)) = _
  rw [wide_star]
  rfl

lemma heat_envelope {V : Type} {s : V → Set Space}
    (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hη : 0 < η) (n : ℕ)
    (hd : ∀ a, ∀ y ∈ s a, ∀ z ∈ s a, ‖y-z‖ ≤ η*Real.sqrt t) :
    Envelope s (heat hv hL ht (n+1)) (markedHeat hv hL ht (1+η))
      (ENNReal.ofReal (cost η)) := by
  intro a i Y Z hy hz hk X
  have hp : drop (Y ∘ swap 0 i) = drop (Z ∘ swap 0 i) := by
    funext k
    apply hk
    exact fun h => (Fin.succ_ne_zero k) ((swap 0 i).injective (h.trans (swap_apply_left 0 i).symm))
  rw [← heat_perm hv hL ht _ (swap 0 i) Y X]
  refine (heat_drop hv hL ht _ _).trans ?_
  rw [markedHeat,relabel_val,wide_val,hp,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,swap_apply_left,← mul_assoc]
  exact mul_le_mul_left (cell_shift L ht hη (hd a (Y i) hy (Z i) hz) (X i)) _

end Bulk.Half
