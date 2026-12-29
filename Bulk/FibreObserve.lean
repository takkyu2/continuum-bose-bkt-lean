module

public import Bulk.FibreBase
public import Bulk.FluxBound
public import Bulk.PinnedSector
public import Bulk.WindPoint

/-! # Winding-resolved traces and the canonical conditional law -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {F : Perm (Fin n) → ℝ}

def mask (w : Wind) (F : Perm (Fin n) → ℝ) : Flux.Test n :=
  fun x π => if x=w then F π else 0

lemma mask_nn (hf : ∀ π, 0 ≤ F π) (w : Wind) : ∀ x π, 0 ≤ mask w F x π :=
  fun _ π => by unfold mask;split <;> simp [hf]

lemma mask_lim (w : Wind) (F : Perm (Fin n) → ℝ) : Limited (mask w F) :=
  fun π => ⟨|F π|,abs_nonneg _,fun x => by unfold mask;split <;> simp⟩

lemma sector (v : Space → ℝ≥0∞) (L T : ℝ) (w : Wind) (F : Perm (Fin n) → ℝ) :
    sectorMean v L T n {w} F = mean v L T (mask w F) := by
  simp [sectorMean,mean,mask,mul_ite]

lemma observe_mask (w : Wind) (F : Perm (Fin n) → ℝ) (G : Cover n) (X : Fin n → Space) :
    observe L (mask w F) G X =
      ∑ π, ENNReal.ofReal (F π) * line (slice L G w) π X := by
  refine sum_congr rfl fun π _ => ?_
  rw [line_slice]
  unfold point
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  by_cases h : ∑ i, u i = w
  · simp [mask,pick,h,mul_comm]
  · simp [mask,pick,h,Ne.symm h]

lemma mass_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (w : Wind) (n : ℕ) :
    mass L w (exactHeat hv hL (one_div_pos.mpr hT) n) =
      ENNReal.ofReal (windProb v L T n w * (partitionFunction v L T n 0).re) := by
  have h := Flux.physical (mask_nn (n:=n) (F:=fun _ => 1) (fun _ => zero_le_one) w)
    (mask_lim w _) hv hL hT
  simp only [Flux.weighted,observe_mask,ENNReal.ofReal_one,one_mul] at h
  rw [mass,← plain_tr]
  exact h

lemma moment_eq {F : Perm (Fin (n+1)) → ℝ} (hf : ∀ π, 0 ≤ F π) (hv : IsRepulsive v)
    (hL : 0 < L) (hT : 0 < T) (w : Wind) :
    moment F (slice L (exactHeat hv hL (one_div_pos.mpr hT) (n+1)) w) =
      ENNReal.ofReal (sectorMean v L T (n+1) {w} F * (partitionFunction v L T (n+1) 0).re) := by
  rw [sector,← Flux.physical (mask_nn hf w) (mask_lim w F) hv hL hT,Flux.weighted,← marked_tr]
  simp only [marked,observe_mask]

def cond (v : Space → ℝ≥0∞) (L T : ℝ) (w : Wind) (F : Perm (Fin n) → ℝ) :=
  sectorMean v L T n {w} F / windProb v L T n w

lemma cond_nn (hf : ∀ π, 0 ≤ F π) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (w : Wind) :
    0 ≤ cond v L T w F := by
  rw [cond,sector]
  exact div_nonneg (mean_nn (mask_nn hf w) hv hL hT)
    (mean_nn (mask_nn (F:=fun _ => 1) (n:=n) (fun _ => zero_le_one) w) hv hL hT)

end Bulk.Half.Fibre
