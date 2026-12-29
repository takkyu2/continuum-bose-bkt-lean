-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Adapted the marked-chain disintegration of LoopChainOpen, retaining interactions.
module

public import Gas.BathFactor
public import BoseGas2D.Gas.LoopChainOpen
public import BoseGas2D.Gas.GasLimit
import Gas.TagSorted

/-! # Extracting a specified length of open interacting chain -/

@[expose] public section
noncomputable section
open MeasureTheory Set Equiv
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Bath
open Disk LoopChain

variable {j n k : ℕ} {ρ L T h : ℝ}

def openMass (ρ L h : ℝ) (m j k : ℕ) (x y : Plane) :=
  ∫⁻ u, chainLinks (jump L h) (endWeight L h y) k u * boltz (E ρ L h m) u
    ∂Measure.pi (mark (startLegs x j) (planeLegs L j) 0)

def opened (ρ L h : ℝ) (m j : ℕ) (x y : Plane) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  chainWeight (planeLegs L j) (jump L h) (E ρ L h m) (startLegs x j) (endWeight L h y) ι

lemma measurable_jump (L h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (jump (j := j) L h)) := measurable_tsum_liftKernel _ _ _

theorem old_sum (ρ L h : ℝ) (m j n : ℕ) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin n), old ρ L h m j σ (fun _ => 1) =
    part (planeLegs L j) (jump L h) (E ρ L h m) n := by
  simp only [old_one]
  rw [sum_lintegral_links (measurable_jump L h j) (measurable_legEnergy (measurable_disk ρ) L h m j),
    ENNReal.inv_mul_cancel_left (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)]

lemma opened_selected (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h)
    (hn : (n:ℝ) ≤ 2*ρ*L^2) (m j k : ℕ) (σ : Perm (Fin n)) (x y : Plane) :
    openMass ρ L h m j k x y * (entry j (k+1) h * old ρ L h m j σ (fun _ => 1)) ≤
      opened ρ L h m j x y (Fin (k+1) ⊕ Fin n) (Sum.inl 0)
        (sumCongr (finRotate (k+1)) σ) := by
  let ν := planeLegs L j
  let α := startLegs x j
  let ψ := endWeight (j := j) L h y
  let π := sumCongr (finRotate (k+1)) σ
  let a := (Sum.inl 0 : Fin (k+1) ⊕ Fin n)
  have hM := measurable_jump L h j
  have hE := measurable_legEnergy (measurable_disk ρ) L h m j
  have hp := measurable_endWeight L h y j
  have hg : Measurable fun w => cutLinks (jump L h) ψ a π w * boltz (E ρ L h m) w :=
    (measurable_cutLinks hM hp _ _).mul (measurable_boltz hE)
  have hl : (fun i : Fin (k+1) => mark α ν a (Sum.inl i)) = mark α ν 0 := by
    funext i; simp [mark,a]
  have hr : (fun i : Fin n => mark α ν a (Sum.inr i)) = fun _ => ν := by
    funext i; simp [mark,a]
  unfold opened chainWeight
  rw [disintegrate (mark α ν a) hg, hl, hr]
  refine (factor hρ hL hh hn m σ (fun _ => 1) (Measure.pi (mark α ν 0))
    (measurable_chainLinks hM hp k)).trans_eq ?_
  refine lintegral_congr fun u => lintegral_congr fun v => ?_
  rw [flows_one]
  dsimp only [π,a]
  rw [cutLinks_sumCongr,cutLinks_finRotate]
  rfl

lemma opened_sum (ρ L T : ℝ) (m j n : ℕ) (x y : Plane) :
    gridOpen (disk ρ) L T m j n x y =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π, opened ρ L (1/T/(j+1)) m j x y (Fin (n+1)) 0 π := by
  let h := 1/T/((j:ℝ)+1)
  let M := jump (j := j) L h
  let ψ := endWeight (j := j) L h y
  let G (w : Paths j (n+1)) :=
    (∑ π : Perm (Fin (n+1)), cutLinks M ψ 0 π w) * boltz (E ρ L h m) w
  have hM := measurable_jump L h j
  have hE := measurable_legEnergy (measurable_disk ρ) L h m j
  have hp := measurable_endWeight L h y j
  have hg : Measurable G :=
    (Finset.measurable_fun_sum _ fun π _ => measurable_cutLinks hM hp _ π).mul
      (measurable_boltz hE)
  refine congrArg ((n ! : ℝ≥0∞)⁻¹ * ·) ?_
  refine (lintegral_cons (startLegs x j) (planeLegs L j) n hg).trans ?_
  have hm (π : Perm (Fin (n+1))) :
      Measurable fun w => cutLinks M ψ 0 π w * boltz (E ρ L h m) w :=
    (measurable_cutLinks hM hp _ _).mul (measurable_boltz hE)
  simp only [G,Finset.sum_mul]
  exact lintegral_finsetSum _ fun π _ => hm π

end BoseGas2D.Gas.Bath
