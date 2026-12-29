module

public import Bulk.CablePart

/-! # Summation of the principal shift and its Gaussian remainder -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cable
open MeasureTheory Finset Unfold Limit Kernel Classical Filter Topology
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum)
open BoseGas2D.Gas.Phase (loss loss_nonneg measurable_loss wave norm_wave)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t h r β C R : ℝ} {n m j k l : ℕ}
    {x y z : Space} {π : Perm (Fin n)} {P : Paths n j} {u : Fin n → Fin 3 → ℤ}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}


lemma traces (hL : 0 < L) (ht : 0 < t) {K : (Fin n → Space) → (Fin n → Space) → ℝ}
    (hK : IsDominated t K) {F : (Fin n → Fin 3 → ℤ) → ℝ} (hF : IsWeight F)
    (hf : ∀ u, 0 ≤ F u) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ π, ∑' u, trace L π u K * ENNReal.ofReal (F u) =
      ENNReal.ofReal (closedSum L n F K) := by
  have := isFiniteMeasure_cellVol hL n
  rw [closedSum,← inv_factorial_mul_ofReal,← sum_tsum_lintegral (isFrame_closed hL n) hK hL ht hF hf]
  rfl

lemma plain_sum (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∑' u, trace L π u (freeKernel t) =
      ENNReal.ofReal (closedSum L n (fun _ => 1) (freeKernel t)) := by
  have hk : IsDominated t (freeKernel (ι:=Fin n) t) :=
    ⟨Trotter.measurable_freeKernel t, Unfold.freeKernel_nonneg ht,fun _ _ => le_rfl⟩
  simpa using traces hL ht hk isWeight_one (fun _ => zero_le_one)

theorem grid_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (ht : 128*(1/T) ≤ L^2) (n j : ℕ) (z : Space) :
    Quay.sample hv hL T n j (Track.lossAt L z) ≤
      ENNReal.ofReal (closedSum L n (Vector.tariff z)
        (Vector.timeSlice v L T (cutoff hv hL) j n)) +
      error n j * ENNReal.ofReal (closedSum L n (fun _ => 1) (freeKernel (2*(1/T)))) := by
  have hb := one_div_pos.mpr hT
  have hh : 0 < 1/T/(j+1:ℝ) := by positivity
  have he : (j+1:ℝ)*(1/T/(j+1:ℝ)) = 1/T := by field_simp
  rw [Quay.sample,expr hv.measurable hL hh]
  have hx (π : Perm (Fin n)) (u) := part_le hv.measurable hL hh
    (j:=j) (by rw [he];exact ht) (cutoff hv hL) z π u
  simp only [he] at hx
  refine le_trans (mul_le_mul_right (sum_le_sum fun π _ => ENNReal.tsum_le_tsum (hx π)) _) ?_
  simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left,sum_add_distrib,← mul_sum,mul_add]
  rw [traces hL hb (isDominated_gridKernel hv.measurable L hb _ _) (Vector.isWeight_tariff z)
      (fun _ => loss_nonneg _),mul_left_comm _ (error n j),plain_sum hL (by positivity)]

end Bulk.Cable
