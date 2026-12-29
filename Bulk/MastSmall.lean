module

public import Bulk.HullBound

/-! # Lowering the source strength while retaining the local volume scale -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

variable {f : Space → ℝ}

lemma less (h : 0 ≤ x) (hx : x ≤ y) (B z : ℝ) :
    fac (x*z) ≤ fac (x*B) * 1 + fac ((x-y)*B) * fac (y*z) := by
  rcases le_total z B with he|he
  · refine le_add_right ?_
    rw [mul_one,fac_le]
    exact mul_le_mul_of_nonneg_left he h
  refine le_add_left ?_
  rw [fac_mul,fac_le]
  linarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr he)]

lemma small (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hx : 0 ≤ x) (he : x ≤ y)
    (hu : laplace v L T y f n ≤ fac (y*B) * Surf.Z v L T n) :
    laplace v L T x f n ≤ 2*(fac (x*B) * Surf.Z v L T n) := by
  have hh : fac ((x-y)*B) * laplace v L T y f n ≤ fac (x*B) * Surf.Z v L T n :=
    (mul_le_mul_right hu _).trans_eq (by rw [← mul_assoc,fac_mul,show (x-y)*B+y*B = x*B by ring])
  rw [two_mul]
  refine le_trans ?_ (add_le_add le_rfl hh)
  have hs := Reef.stop_branch hv hL hT n (fac (x*B))
  rw [← hs]
  unfold laplace mean
  rw [mul_left_comm (fac ((x-y)*B)),← lintegral_const_mul' _ _ (fac_fin _),← mul_add,
    ← lintegral_add_left (show Measurable (fun P : Vec Space n => fac (x*B) * symHeat v L (1/T) P P)
      from measurable_const.mul (diag_meas hv hL (one_div_pos.mpr hT) n))]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← mul_assoc (fac ((x-y)*B)),← add_mul]
  have hw := less hx he B (∑ i, f (P i))
  rw [mul_one] at hw
  exact mul_le_mul_left hw _

end Bulk.Mast
