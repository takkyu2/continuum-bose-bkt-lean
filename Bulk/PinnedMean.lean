module

public import Bulk.PinnedLabel

/-! # Particle-averaged statistics in a sector equal those of label zero -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

open Finset
open BoseGas2D.Gas (orbit)
open BoseGas2D.Gas.Tag (relabel)
variable {v : Space → ℝ≥0∞} {L : ℝ} (E : Event)

lemma mono (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {F G : Perm (Fin n) → ℝ}
    (h : ∀ π, F π ≤ G π) :
    value E v L T F ≤ value E v L T G := by
  rw [value_eq,value_eq]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (h π) ?_) (by positivity))
    (Tag.partition_pos hv hL hT _).le
  exact weight_nn E L (isDominated_planeKernel hv.measurable L (one_div_pos.mpr hT)) _

lemma scale (v : Space → ℝ≥0∞) (L T c : ℝ) (F : Perm (Fin n) → ℝ) :
    value E v L T (fun π => c * F π) = c * value E v L T F := by
  rw [value_eq,value_eq]
  unfold mass
  simp_rw [mul_assoc c,← Finset.mul_sum]
  ring

lemma add (v : Space → ℝ≥0∞) (L T : ℝ) (F G : Perm (Fin n) → ℝ) :
    value E v L T (fun π => F π + G π) =
      value E v L T F + value E v L T G := by
  rw [value_eq,value_eq,value_eq]
  unfold mass
  simp_rw [add_mul,sum_add_distrib]
  ring

lemma sum_mean {ι : Type*} [Fintype ι] (v : Space → ℝ≥0∞) (L T : ℝ) (F : ι → Perm (Fin n) → ℝ) :
    value E v L T (fun π => ∑ i, F i π) = ∑ i, value E v L T (fun π => F i π) := by
  simp_rw [value_eq,mass,Finset.sum_mul]
  rw [sum_comm,← Finset.sum_div,← Finset.mul_sum]


lemma label (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (f : ℕ → ℝ) (e : Perm (Fin n)) (i : Fin n) :
    value E v L T (fun π : Perm (Fin n) => f (orbit π (e i)).card) =
      value E v L T (fun π : Perm (Fin n) => f (orbit π i).card) := by
  rw [value_eq,value_eq]
  unfold mass
  conv_lhs => rw [← Equiv.sum_comp e.permCongr]
  simp_rw [relabel,card_map,weight_perm E hv hL (one_div_pos.mpr hT)]

lemma all (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (f : ℕ → ℝ) :
    value E v L T (fun π : Perm (Fin (n+1)) => ∑ i, f (orbit π i).card) =
      ((n:ℝ)+1) * value E v L T (fun π : Perm (Fin (n+1)) => f (orbit π 0).card) := by
  have h (i : Fin (n+1)) := label E hv hL hT f (Equiv.swap 0 i) 0
  simp only [Equiv.swap_apply_left] at h
  rw [sum_mean E v L T (fun i π => f (orbit π i).card)]
  simp_rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Bulk.Pinned
