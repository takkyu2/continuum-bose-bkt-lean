module

public import Gas.OpenSelect
import Gas.TagSorted
import BoseGas2D.Gas.Unfold

/-! # Lower bound from a single open-chain length, with the physical factorials -/

public section
noncomputable section
open MeasureTheory Set Equiv
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Bath
open Disk LoopChain

variable {j n k : ℕ} {ρ L T h : ℝ}

lemma factorial_factor (n : ℕ) (x : ℝ≥0∞) :
    (n ! : ℝ≥0∞)⁻¹ * x = ((n+1:ℕ) : ℝ≥0∞) * (((n+1)! : ℝ≥0∞)⁻¹ * x) := by
  rw [Nat.factorial_succ,Nat.cast_mul,ENNReal.mul_inv (by left; simp) (by left; finiteness),
    ← mul_assoc,← mul_assoc, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),
    one_mul]

theorem pick (hρ : 0 < ρ) (hL : 0 < L) (hT : 0 < T) (hn : (n:ℝ) ≤ 2*ρ*L^2)
    (hk : k ≤ n) (m j : ℕ) (x y : Plane) :
    let h := 1/T/((j:ℝ)+1)
    openMass ρ L h m j k x y * (entry j (k+1) h * gridPart (disk ρ) L T m j (n-k)) ≤
      gridOpen (disk ρ) L T m j n x y := by
  intro h
  have hs := Tag.sort
    (fun ι [Fintype ι] [DecidableEq ι] => opened ρ L h m j x y ι)
    (fun ι κ _ _ _ _ e a π => chainWeight_relabel ι κ e a π) n
  rw [opened_sum,factorial_factor,hs]
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => ((n-r)! : ℝ≥0∞)⁻¹ *
    ∑ σ : Perm (Fin (n-r)), opened ρ L h m j x y (Fin (r+1) ⊕ Fin (n-r))
      (Sum.inl 0) (sumCongr (finRotate (r+1)) σ)) (fun _ _ => bot_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hp : gridPart (disk ρ) L T m j (n-k) =
      ((n-k)! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin (n-k)), old ρ L h m j σ (fun _ => 1) :=
    (old_sum ρ L h m j (n-k)).symm
  rw [hp, mul_left_comm (entry _ _ _) _ _,mul_left_comm _ (((n-k)! : ℝ≥0∞)⁻¹),
    Finset.mul_sum, Finset.mul_sum]
  have hnk : ((n-k : ℕ):ℝ) ≤ 2*ρ*L^2 := (Nat.cast_le.mpr (Nat.sub_le n k)).trans hn
  exact mul_le_mul_right (Finset.sum_le_sum fun σ _ => opened_selected hρ hL
    (by unfold h; positivity) hnk m j k σ x y) _

lemma one_path (ρ : ℝ) (hL : 0 < L) (hT : 0 < T) (m j : ℕ) (x y : Plane) :
    openMass ρ L (1/T/(j+1)) m j 0 x y =
      ENNReal.ofReal (periodicHeat L (1/T) (y-x)) := by
  let h := 1/T/((j:ℝ)+1)
  have he (u : Paths j 1) : boltz (E ρ L h m) u = 1 := by
    simp [boltz,pairSum]
  have h₀ : openMass ρ L h m j 0 x y =
      openChain (planeLegs L j) (jump L h) (startLegs x j) (endWeight L h y) 0 := by
    rw [openMass,LoopChain.openChain_eq (measurable_jump L h j) (measurable_endWeight L h y j)]
    exact lintegral_congr fun u => by rw [he,mul_one]
  refine h₀.trans ?_
  have hg := openChain_planeLegs hL (one_div_pos.mpr hT) j 0 x y
  simp only [Nat.cast_zero,zero_add,one_mul] at hg
  exact hg

lemma entry_eq (hT : 0 < T) (k j : ℕ) :
    entry j k (1/T/(j+1)) = ENNReal.ofReal (Real.exp (-(k * (2*Real.pi/T)))) := by
  unfold entry
  congr 3
  field_simp

end BoseGas2D.Gas.Bath
