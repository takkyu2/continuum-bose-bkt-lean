module

public import Bulk.ShiftPass
public import Bulk.WindPoint
public import Bulk.TwistFormula

/-! # Estimate the complementary event by the three directional moments -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Classical
open scoped ENNReal
open Bulk.Cut

open Bulk.Vector Bulk.Limit Bulk.Block
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}
open Bulk.Winding Bulk.Cube Bulk.Axes
open scoped Nat
variable {z : Space} {w : Fin 3 → ℤ} {D J H t : ℝ}

lemma real_code (u : Fin n → Fin 3 → ℤ) (hz : Function.Injective (code z)) (hD : 0 < D) :
    price z w D J (projected z u) ≤
      (∑ i, projected (basis i) u ^ 2) / D^2 + J * (if ∑ i, u i = w then 1 else 0) := by
  rw [price,shift_code]
  refine add_le_add ?_ ?_
  · split
    · positivity
    rename_i hn
    have h : ¬ inside D (∑ i, u i) := fun h => hn ⟨_,h,rfl⟩
    unfold inside at h
    push Not at h
    obtain ⟨a,ha⟩ := h
    have e : |projected (basis a) u| = |((∑ i, u i) a:ℝ)| := by
      simp [basis_proj,Finset.sum_apply]
    rw [one_le_div (by positivity)]
    refine le_trans ?_ (Finset.single_le_sum (f:=fun i => projected (basis i) u ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ a))
    exact sq_le_sq.mpr (by rw [e,abs_of_pos hD];exact ha.le)
  · simp [hz.eq_iff]

lemma bound_moment (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hn : 0 < n) (a : Fin 3) :
    moment v L T n (basis a) ≤ 2*n / (L^2*T) * (partitionFunction v L T n 0).re := by
  have hp := Tag.partition_pos hv hL hT n
  have h := (upper hv hL hT n (basis a)).2
  rw [Axes.evaluate hv hL hT,EuclideanSpace.norm_sq_eq] at h
  simp [basis] at h
  unfold basis
  field_simp at h ⊢
  linarith

lemma pay_move (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {f : (Fin n → Fin 3 → ℤ) → ℝ} (hf : ∀ u, 0 ≤ f u) {C : ℝ} (hf' : ∀ u, f u ≤ C) :
    closedSum L n f (planeKernel v L (1/T)) =
      (n ! : ℝ)⁻¹ * ∑' g : Move n, wt v L (1/T) g * f g.shift := by
  have ht := one_div_pos.mpr hT
  have hs : Summable fun g : Move n => wt v L (1/T) g * f g.shift :=
    Summable.of_nonneg_of_le (fun g => mul_nonneg (wt_pos hv L ht g) (hf _))
      (fun g => mul_le_mul_of_nonneg_left (hf' _) (wt_pos hv L ht g))
      ((wt_summable hv hL ht n).mul_right C)
  rw [sum_move hs,closedSum,shiftSum]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => tsum_congr fun u => mul_comm _ _)

end Bulk.RelayShift
