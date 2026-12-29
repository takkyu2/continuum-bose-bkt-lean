module

public import Gas.OpenPick
public import Gas.TagFixed
public import Gas.Spatial
import all BoseGas2D.Gas.LimitLower

/-! # Passing a lower bound for a specified open path to the canonical density matrix -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Bath
open Disk Limit Tag

variable {k n : ℕ} {ρ L T b : ℝ} {x y : Plane}

def step (ρ T : ℝ) := Real.exp (-(2*Real.pi/T)) / ((1 + 8*(T+1)/ρ) * Real.exp 1)

lemma step_pos (hρ : 0 < ρ) (hT : 0 < T) : 0 < step ρ T := by unfold step; positivity

lemma step_ratio (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ (n:ℝ)) (hk : k ≤ n) :
    step ρ T ^ k * partition ρ L T n ≤
      Real.exp (-(k * (2*Real.pi/T))) * partition ρ L T (n-k) := by
  have hρp := one_pos.trans_le hρ
  let A := (1+8*(T+1)/ρ)*Real.exp 1
  have ha : 0 < A := by unfold A; positivity
  have h := Tag.reverse hρ hL hT hge hk
  rw [step,div_pow,← Real.exp_nat_mul,mul_neg]
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ Real.exp (-(k * (2*Real.pi/T))) / A^k)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

lemma grid_open_limit (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (x y : Plane) :
    Tendsto (fun j => openSum L n x y (grid ρ L T j (n+1))) atTop
      (𝓝 (openSum L n x y (planeKernel (disk ρ) L (1/T)))) := by
  have ht := one_div_pos.mpr hT
  refine tendsto_openSum hL ht x y (fun j => isDominated_gridKernel (measurable_disk ρ) L ht 1 j) ?_
  intro X Y
  rw [plane_eq hρ L ht]
  exact tendsto_gridKernel_energy (measurable_disk ρ) L ht 1 X Y

lemma estimate (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hle : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2)
    (hk : k ≤ n) (hb : 0 ≤ b)
    (h : ∀ j : ℕ, ENNReal.ofReal b ≤ openMass ρ L (1/T/(j+1)) 1 j k x y) :
    b * step ρ T ^ (k+1) ≤ row ρ L T n x y := by
  have hL0 := one_pos.trans_le hL
  have hρp := one_pos.trans_le hρ
  have hv := measurable_disk ρ
  have hz := partition_pos hρ hL0 hT (n+1)
  rw [row, densityMatrix_eq hv hL0 hT, Complex.ofReal_re]
  have he : partition ρ L T (n+1) =
      closedSum L (n+1) (fun _ => 1) (planeKernel (disk ρ) L (1/T)) := by
    rw [partition,partitionFunction_zero hv hL0 hT,Complex.ofReal_re]
  rw [← he, le_div_iff₀ hz, mul_assoc]
  have hs := step_ratio hρ hL hT hge (Nat.succ_le_succ hk)
  rw [Nat.add_sub_add_right] at hs
  refine (mul_le_mul_of_nonneg_left hs hb).trans ?_
  refine le_of_tendsto_of_tendsto'
    (((grid_part_limit hρ hL0 hT (n-k)).const_mul _).const_mul b)
    (grid_open_limit hρ hL0 hT n x y) fun j => ?_
  have hK := isDominated_gridKernel (ι := Fin (n+1)) hv L (one_div_pos.mpr hT) 1 j
  apply (ENNReal.ofReal_le_ofReal_iff (openSum_nonneg hK)).mp
  have h₁ : gridPart (disk ρ) L T 1 j (n-k) =
      ENNReal.ofReal (mass L (grid ρ L T j (n-k)) (fun _ => 1)) := by
    rw [LimitLower.gridPart_eq hv hL0 hT,mass_one]; rfl
  rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_mul (Real.exp_pos _).le,← h₁]
  have hn : (n:ℝ) ≤ 2*ρ*L^2 := (Nat.cast_le.mpr (Nat.le_succ n)).trans hle
  have hp := pick hρp hL0 hT hn hk 1 j x y
  dsimp only at hp
  rw [entry_eq hT, LimitLower.gridOpen_eq hv hL0 hT] at hp
  exact (mul_le_mul_left (h j) _).trans hp

theorem heat_floor (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hge : ρ/2*L^2 ≤ ((n+1:ℕ):ℝ)) (hle : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) (x y : Plane) :
    periodicHeat L (1/T) (y-x) * step ρ T ≤ row ρ L T n x y := by
  have hl := one_pos.trans_le hL
  simpa only [zero_add,pow_one] using estimate (x := x) (y := y) hρ hL hT hge hle (Nat.zero_le n)
    (LoopBounds.periodicHeat_nonneg L (one_div_pos.mpr hT) (y-x)) fun j =>
      (one_path ρ hl hT 1 j x y).ge

end BoseGas2D.Gas.Bath
