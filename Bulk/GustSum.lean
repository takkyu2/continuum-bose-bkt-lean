module

public import Bulk.GustClip

/-! # Absolute convergence of the marked winding sums and clipping loss -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gust
open MeasureTheory Cut Bulk.Vector Half.Flux
open scoped ENNReal Nat

variable {n k : ℕ} {v : Space → ℝ≥0∞} {L T d t r A ε c η M δ : ℝ} {z : Space}

abbrev Score (n : ℕ) := Half.Flux.Test n
def Good (F : Score n) := ∀ w π, 0 ≤ F w π ∧ F w π ≤ 1

def load (v : Space → ℝ≥0∞) (L T : ℝ) (F : Score n) (g : Move n) :=
  wt v L (1/T) g * F (∑ i, g.shift i) g.perm

def Z (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) := ∑' g : Move n, wt v L (1/T) g

lemma mass_eq (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (n : ℕ) :
    (partitionFunction v L T n 0).re = (n ! : ℝ)⁻¹ * Z v L T n := by
  rw [← Vector.zero hv.measurable hl ht n 0,char_eq hv hl ht,char_zero,Z]

lemma Z_pos (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (n : ℕ) :
    0 < Z v L T n := by
  have h := Tag.partition_pos hv hl ht n
  rw [mass_eq hv hl ht] at h
  exact pos_of_mul_pos_right h (by positivity)

lemma mean_Z (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    {F : Score n} (hs : Summable (load v L T F)) :
    mean v L T F * Z v L T n = ∑' g, load v L T F g := by
  have h (π : Perm (Fin n)) (u : Lifts n) :
      load v L T F ⟨π,u⟩ = F (∑ i, u i) π * liftTrace v L T π u := mul_comm _ _
  rw [sum_move hs,mean,boseMean,mass_eq hv hl ht]
  simp only [h]
  rw [mul_div_mul_left _ _ (by positivity : (n ! : ℝ)⁻¹ ≠ 0),div_mul_cancel₀ _ (Z_pos hv hl ht n).ne']

def tilt (L T : ℝ) (z : Space) (F : Score n) : Score n :=
  fun w π => square L T n z w * F w π

def small (L T M : ℝ) (z : Space) (F : Score n) : Score n :=
  fun w π => clip M (square L T n z w) * F w π

variable {F : Score n}

lemma Good.small (hF : Good F) (ht : 0 < T) (hm : 0 < M) (L : ℝ) (z : Space) :
    Good (Gust.small L T M z F) := by
  intro w π
  have h := clip_range hm (square_nn (L:=L) ht n z w)
  exact ⟨mul_nonneg h.1 (hF w π).1,(mul_le_of_le_one_right h.1 (hF w π).2).trans h.2⟩

lemma Good.sums (hF : Good F) (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) :
    Summable (load v L T F) :=
  Summable.of_nonneg_of_le (fun g => mul_nonneg (wt_pos hv L (one_div_pos.mpr ht) g) (hF _ _).1)
    (fun g => mul_le_of_le_one_right (wt_pos hv L (one_div_pos.mpr ht) g) (hF _ _).2)
    (wt_summable hv hl (one_div_pos.mpr ht) n)

lemma Good.tilt_sums (hF : Good F) (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T) (z : Space) :
    Summable (load v L T (tilt L T z F)) := by
  have h0 (g : Move n) := wt_pos hv L (one_div_pos.mpr ht) g
  refine Summable.of_nonneg_of_le (fun g =>
    mul_nonneg (h0 g) (mul_nonneg (square_nn ht _ _ _) (hF _ _).1)) (fun g => ?_)
    ((sum_finite hv hl ht n z).mul_left (rate L T n))
  rw [load,tilt]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (square_nn ht _ _ _) (hF _ _).2) (h0 g)).trans_eq ?_
  rw [square,component_eq]
  exact mul_left_comm _ _ _

end Bulk.Gust
