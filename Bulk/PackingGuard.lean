module

public import Bulk.PackingCost
public import Bulk.PackingTail
public import Bulk.GapCover

/-! # Only one nearby endpoint can contribute at the full height -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

variable {A : ℝ}

structure Guard (v : Space → ℝ≥0∞) (L ζ A : ℝ) : Prop where
  rep : IsRepulsive v
  side : 2 < L
  sep : 0 < ζ
  small : ζ ≤ 1
  pos : 0 < A
  height : ∀ x, pairValue v L x ≤ ENNReal.ofReal A
  away : ∀ x, ζ/4 < torusNorm L x → pairValue v L x = 0

lemma guard (hv : IsRepulsive v) (hL : 2 < L) (hz : 0 < ζ) (hz1 : ζ ≤ 1)
    (hr : ∀ x, ζ/4 < ‖x‖ → v x = 0) (hA : 0 < A) (hb : ∀ x, v x ≤ ENNReal.ofReal A) :
    Guard v L ζ A := by
  refine ⟨hv,hL,hz,hz1,hA,?_,?_⟩
  · intro x
    rw [pairValue_eq hv.even]
    by_cases hu : ∃ u, ‖x+period L u‖ ≤ 1
    · obtain ⟨u,hu⟩ := hu
      rw [tsum_eq_single u fun w hw => hr _ (lt_of_not_ge fun he =>
        hw (Soft.image_unique hL (by linarith : ‖x+period L w‖ ≤ 1) hu))]
      exact hb _
    · push Not at hu
      simp only [fun u => hr _ (show ζ/4 < ‖x + period L u‖ by linarith [hu u]),tsum_zero,zero_le]
  · intro x hx
    rw [pairValue_eq hv.even]
    simp only [fun u => hr _ (hx.trans_le (Choice.torusNorm_le L x u)),tsum_zero]

def near (L ζ : ℝ) (a x : Space) : ℝ := if torusNorm L (a-x) ≤ ζ/2 then 1 else 0

lemma near_nn (L ζ : ℝ) (a x : Space) : 0 ≤ near L ζ a x := by unfold near;split <;> simp

lemma Guard.charge (hg : Guard v L ζ A) (m : ℕ) (a x y : Space) :
    cost v L m x y ≤ A * (near L ζ a x + far ζ a y) := by
  have hA := hg.pos
  have hn := near_nn L ζ a x
  have hf := (far_bounds ζ a y).1
  have hc := cost_le v L m x y
  by_cases hd : ζ/4 < torusNorm L (y-x)
  · rw [hg.away _ hd,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at hc
    exact hc.trans (by positivity)
  have hi := (ENNReal.ofReal_le_ofReal_iff hA.le).mp (hc.trans (hg.height _))
  refine hi.trans (le_mul_of_one_le_right hA.le ?_)
  by_cases hh : ζ/4 ≤ ‖y-a‖
  · rw [far,if_pos hh];linarith
  have hr := Choice.torusNorm_triangle L (y-x) (a-y)
  rw [show y-x+(a-y)=a-x by abel,norm_sub_rev a y] at hr
  rw [near,if_pos (show torusNorm L (a-x) ≤ ζ/2 by linarith)]
  linarith

lemma two_close {b : Space} (h1 : torusNorm L (a-x) ≤ ζ/2)
    (h2 : torusNorm L (b-x) ≤ ζ/2) : torusNorm L (a-b) ≤ ζ := by
  have he := Survive.torusNorm_add_le L (a-x) (x-b)
  rw [show a-x+(x-b)=a-b by abel,Choice.torusNorm_sub_comm L x b] at he
  linarith

lemma near_sum (hz : 0 < ζ) (e : ι → Space) (S : Finset ι)
    (hs : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ζ < torusNorm L (e i-e k))
    (ha : ∀ i ∈ S, ζ < torusNorm L (e i-a)) (x : Space) :
    ∑ i ∈ S, near L ζ (e i) x ≤ far ζ a x := by
  by_cases h : ∃ i ∈ S, torusNorm L (e i-x) ≤ ζ/2
  · obtain ⟨i,hi,hx⟩ := h
    have he (k) (hk : k ∈ S) (hne : k ≠ i) : near L ζ (e k) x = 0 :=
      ite_eq_right fun h => (hs k hk i hi hne).not_ge (two_close h hx)
    rw [Finset.sum_eq_single_of_mem i hi he,near,if_pos hx]
    have hh : ζ/4 ≤ ‖x-a‖ := by
      have ht := Choice.torusNorm_triangle L (e i-x) (x-a)
      rw [show e i-x+(x-a)=e i-a by abel] at ht
      linarith [ha i hi]
    rw [far,if_pos hh]
  push Not at h
  rw [Finset.sum_eq_zero fun i hi => show near L ζ (e i) x = 0 from ite_eq_right (h i hi).not_ge]
  exact (far_bounds _ _ _).1

end Bulk.Packing
