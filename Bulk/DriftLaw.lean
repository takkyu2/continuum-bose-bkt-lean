module

public import Bulk.DriftRaise
public import Bulk.WindEvent
public import Bulk.PinnedSector

/-! # The law in a winding sector after translating every lift -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Winding

open MeasureTheory Bulk.Vector Limit Cut Bulk.Cube
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

open Classical

def slice (w : Fin 3 → ℤ) (F : Event n) : Event n :=
  fun π u => ∑ i, u i = w ∧ F π u

def up (b : Fin 3 → ℤ) (F : Event n) : Event n :=
  fun π u => F π (fun i => u i + b)

theorem boost_event (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (w b : Fin 3 → ℤ) (F : Event n) :
    prob v L T (slice (w+n • b) F) =
      tiltCost L T n w b * prob v L T (slice w (up b F)) := by
  rw [prob_eq_sum hv hL hT,prob_eq_sum hv hL hT,← mul_div_assoc,mul_left_comm]
  congr 2
  rw [← (raiseAll n b).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [raise_wt hv hL hT hn]
  have he : slice (w+n • b) F (raiseAll n b g).perm (raiseAll n b g).shift ↔
      slice w (up b F) g.perm g.shift := by
    change (wind (raiseAll n b g) = _ ∧ _) ↔ (wind g = _ ∧ _)
    rw [raise_wind,add_left_inj]
    rfl
  by_cases h : slice w (up b F) g.perm g.shift
  · have hw : wind g = w := h.1
    rw [hw,mul_assoc]
    simp only [mark,if_pos h,if_pos (he.mpr h)]
  simp only [mark,if_neg h,if_neg (mt he.mp h),mul_zero]

lemma boost_single (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (w b : Fin 3 → ℤ) (F : Perm (Fin n) → ℝ) :
    sectorMean v L T n {w+n • b} F =
      tiltCost L T n w b * sectorMean v L T n {w} F := by
  rw [sectorMean,sectorMean,boseMean,boseMean,← mul_div_assoc,mul_left_comm]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  let e : Equiv.Perm (Fin n → Fin 3 → ℤ) := Equiv.addRight (fun _ => b)
  rw [← e.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have h : liftTrace v L T π (e u) = tiltCost L T n (∑ i, u i) b * liftTrace v L T π u :=
    raise_wt hv hL hT hn ⟨π,u⟩ b
  rw [h]
  simp only [e,Equiv.coe_addRight,Pi.add_apply,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Set.mem_singleton_iff,add_left_inj]
  split_ifs with hu
  · rw [hu]
    ring
  simp

lemma slice_perm (v : Space → ℝ≥0∞) (L T : ℝ) (w : Fin 3 → ℤ) (F : Perm (Fin n) → Prop) :
    prob v L T (slice w (fun π _ => F π)) =
      sectorMean v L T n {w} (fun π => if F π then 1 else 0) := by
  unfold prob sectorMean
  congr 1
  funext π u
  simp only [slice,Set.mem_singleton_iff]
  by_cases hw : ∑ i, u i = w <;> by_cases h : F π <;> simp [h,hw]

lemma mass_one (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Fin 3 → ℤ) :
    sectorMean v L T n {w} (fun _ => 1) = windProb v L T n w := by
  unfold sectorMean windProb
  congr 1
  funext π u
  by_cases h : ∑ i, u i = w <;> simp [h]

end Bulk.Winding
