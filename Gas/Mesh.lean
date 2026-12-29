module

public import Gas.TagTransfer
public import Gas.Close
public import Gas.Diagonal
public import BoseGas2D.Gas.Unfold
import BoseGas2D.Gas.UnfoldGrid
import BoseGas2D.Gas.LoopGasSplit

/-! # A tagged law at one intermediate time on the physical time grid -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Seam

open Cut Limit

/-- The cut time is r of the j+1 equal time steps. -/
structure Mesh where
  v : ℝ → ℝ≥0∞
  L : ℝ
  T : ℝ
  m : ℕ
  j : ℕ
  r : ℕ
  hv : Measurable v
  hL : 0 < L
  hT : 0 < T
  hr : 1 ≤ r
  hj : r ≤ j

namespace Mesh
variable (t : Mesh) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def step : ℝ := 1/t.T/((t.j : ℝ)+1)

def back : ℕ := t.j + 1 - t.r

theorem pos : 0 < t.step := by have := t.hT; unfold step; positivity

theorem rest : 1 ≤ t.back := by have := t.hj; unfold back; omega

def arm (r : ℕ) (A Y : ι → Plane) :=
  ENNReal.ofReal (gridKernel (energy t.v t.L t.m) t.step (r-1) A Y)

def endAt (π : Perm ι) (u : ι → Fin 2 → ℤ) (A : ι → Plane) :=
  fun i => A (π i) + period t.L (u i)

def density (π : Perm ι) (u : ι → Fin 2 → ℤ) (A Y : ι → Plane) :=
  t.arm t.r A Y * t.arm t.back Y (t.endAt π u A)

def raw (π : Perm ι) (H : (ι → Plane) → (ι → Plane) → ℝ≥0∞) :=
  ∑' u, ∫⁻ A, ∫⁻ Y, t.density π u A Y * H A Y ∂volume
    ∂(Measure.pi fun _ => volume.restrict (cell t.L))

def total (n : ℕ) (H : Perm (Fin n) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π, t.raw π (H π)

theorem arm_meas (r : ℕ) : Measurable (Function.uncurry (t.arm (ι := ι) r)) :=
  measurable_ofReal_gridKernel (Unfold.measurable_energy t.hv t.L t.m) _ _

theorem density_meas (π : Perm ι) (u : ι → Fin 2 → ℤ) :
    Measurable (Function.uncurry (t.density π u)) := by
  have he : Measurable (t.endAt π u) := by unfold endAt; fun_prop
  exact (t.arm_meas t.r).mul ((t.arm_meas t.back).comp
    (measurable_snd.prodMk (he.comp measurable_fst)))

theorem raw_one (π : Perm (Fin n)) :
    t.raw π (fun _ _ => 1) =
      Tag.sector (cellLegs t.L t.j) (legKernel (periodicHeat t.L t.step))
        (legEnergy t.v t.L t.step t.m) π := by
  have := isFiniteMeasure_cellVol t.hL n
  have ht : 0 < 1/t.T := one_div_pos.mpr t.hT
  have hu := (isFrame_closed t.hL n π).tsum_lintegral
    (isDominated_gridKernel t.hv t.L ht t.m t.j) t.hL ht isWeight_one fun _ => zero_le_one
  simp only [one_mul, ENNReal.ofReal_one, mul_one] at hu
  rw [step,Tag.grid_sector t.hv t.hL t.hT,Tag.weight,← hu]
  unfold raw
  simp only [cellVol,Unfold.restrict_cell_pi,mul_one]
  refine tsum_congr fun u => lintegral_congr fun A => ?_
  have hc := arms_comp t.hv t.L t.hT t.m t.j t.hr t.rest
    (show t.j+1=t.r+t.back by have := t.hj; unfold back; omega) A (t.endAt π u A)
  simp only [armsKernel,Nat.add_sub_cancel] at hc
  exact hc.symm

theorem total_eq (H : Perm (Fin n) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞)
    (hm : ∀ π, Measurable (Function.uncurry (H π))) :
    t.total n H = (n ! : ℝ≥0∞)⁻¹ * ∫⁻ A, ∑' g : Move n, ∫⁻ Y,
        t.density g.perm g.shift A Y * H g.perm A Y ∂volume ∂cellVol t.L n := by
  have h (g : Move n) : Measurable fun A => ∫⁻ Y,
      t.density g.perm g.shift A Y * H g.perm A Y :=
    ((t.density_meas g.perm g.shift).mul (hm g.perm)).lintegral_prod_right'
  rw [cellVol,Unfold.restrict_cell_pi,lintegral_tsum fun g => (h g).aemeasurable,tsum_move]
  rfl

theorem raw_mul (π : Perm ι) (H : (ι → Plane) → (ι → Plane) → ℝ≥0∞) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : t.raw π (fun A Y => c * H A Y) = c * t.raw π H := by
  unfold raw
  simp only [mul_left_comm _ c,lintegral_const_mul' _ _ hc,ENNReal.tsum_mul_left]

theorem total_const (F : Perm (Fin n) → ℝ) :
    t.total n (fun π _ _ => ENNReal.ofReal (F π)) = Tag.z t.v t.L t.T t.m t.j F := by
  unfold total Tag.z
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  have h := t.raw_mul π (fun _ _ => 1) (c := ENNReal.ofReal (F π)) ENNReal.ofReal_ne_top
  simp only [mul_one,t.raw_one] at h
  exact h

end Mesh
end BoseGas2D.Gas.Seam
