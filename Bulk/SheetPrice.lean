module

public import Bulk.SheetRect

/-! # Hitting any given planar codeword from the central rectangle -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open Finset Classical Phase
open Bulk.RelayShift (coin price price_nn price_le price_meas hit_one flip_expansion
  near inside alpha alpha_pos localMass coin_nn coin_target window window_mass window_sub subset_floor)
open Bulk.Roll (Cost fan)
variable {m n : ℕ} {z : Plane} {w : Fin 2 → ℤ} {a G L D J H U r t : ℝ}

def locate (z : Plane) (t : ℝ) (i j : ℕ) := t + j*z 1 + i*z 0

lemma fan_rect (z : Plane) (n : ℕ) (p : ℝ → ℝ) (t : ℝ) :
    fan (pad z) n p t = rect n (fun i j => p (locate z t i j)) := by
  simp only [fan_two,flip_expansion,rect,locate,nsmul_eq_mul]

lemma price_floor (hm : 4 ≤ m) (hU : Real.sqrt m + D + H ≤ U) (h : 2*U ≤ m)
    (hw : ∀ i, |(w i:ℝ)| ≤ H) (hJ : 0 ≤ J) (hc : alpha^2 ≤ localMass m U ^ 2 * J)
    (z : Plane) (t : ℝ) :
    alpha^2 ≤ fan (pad z) (2*m) (price (pad z) (embed w) D J) t := by
  rw [fan_rect]
  have hp (i j : ℕ) := price_nn (z:=pad z) (w:=embed w) (D:=D) hJ (locate z t i j)
  by_cases he : ∃ i ∈ window m, ∃ j ∈ window m, locate z t i j ∈ near (pad z) D
  · obtain ⟨i,hi,j,hj,v,hv,he⟩ := he
    obtain ⟨l,ha,h₀⟩ := hit_one hi (hv 0) (hw 0) hU h
    obtain ⟨b,hb,h₁⟩ := hit_one hj (hv 1) (hw 1) hU h
    refine hc.trans (target_floor hp (by omega) h ha hb hJ ?_)
    have e : locate z t l b = Bulk.RelayShift.code (pad z) (embed w) := by
      rw [locate,h₀,h₁,pad_code]
      simp [Bulk.RelayShift.code,code,Fin.sum_univ_three,Fin.sum_univ_two,locate,pad] at he ⊢
      linarith only [he]
    rw [price,if_pos e]
    split <;> linarith
  · push Not at he
    refine window_floor hm hp ?_
    intro i hi j hj
    rw [price,if_neg (he i hi j hj)]
    split <;> linarith

end BoseGas2D.Gas.Sheet
