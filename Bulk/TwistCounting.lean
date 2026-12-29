module

public import Bulk.TwistDiagonal
public import Gas.Propagation
public import Bulk.GridLowerWeights

/-! # Applying geometric contraction to the time grid -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace Bulk.Vector

open Limit Block Cut GridLower BoseGas2D.Gas.Phase
open BoseGas2D.Gas.Block (pair time_blocks)

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n m j r : ℕ}

theorem rest_pair (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    (m j r : ℕ) {W : (Fin n → Space) → (Fin n → Space) → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) :
    pair (cellVol L n) (mass (move L) W) (P v L T m j n (j+1-2*r)) =
      (n ! : ℝ≥0∞) * restMean v L T m j r W := by
  let s := j + 1 - 2*r
  have hF : IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) := isFold_move hL n
  have hK := isInvariant_arms (n := n) hv L hT m j s
  have he (b A : Fin n → Space) : restWeight v L T m j r b A = P v L T m j n s b A :=
    (tsum_move (fun g => armsKernel v L T m j s b (move L g A))).symm
  rw [restMean, ← lintegral_const_mul' _ _ hF.ne_top]
  refine lintegral_congr fun A => ?_
  simp_rw [he]
  have hm : Measurable fun b => P v L T m j n s b A * W A b :=
    ((measurable_mass hF hK).comp measurable_prodMk_right).mul (hW.comp measurable_prodMk_left)
  rw [hF.fold _ hm]
  refine lintegral_congr fun B => ?_
  simp only [P,mass,hF.tsum_left' hK,ENNReal.tsum_mul_left]
  exact mul_comm _ _

set_option maxHeartbeats 800000 in
theorem many (hv : Measurable v) (hL : 0 < L) (hT : 0 < T)
    {t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t*(2*r) ≤ j)
    (z : Space) {a δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    {W : (Fin n → Space) → (Fin n → Space) → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W))
    (hcap : ∀ A b, W A b ≤ ENNReal.ofReal (1-a) * armsKernel v L T m j (2*r) A b)
    (hE : ENNReal.ofReal ((1-δ)*(1-a)) * restMean v L T m j r (armsKernel (n := n) v L T m j (2*r)) ≤
      restMean v L T m j r W)
    (hcut : ∀ A b (g : (Fin n → Space) → ℝ), Measurable g →
      (∀ y (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ),
        g (fun i => y (σ i) + period L (u i)) = g y) →
      W A b ≤ ∫⁻ y, middleDensity v L T m j r A b y *
        ENNReal.ofReal (loss (level z L y - level z L A - g y))) :
    diagonal v L T m j n (fun _ => 1) ≤ diagonal v L T m j n (tariff z) +
      ENNReal.ofReal (δ+(1-δ)*a^t) * diagonal v L T m j n (fun _ => 1) := by
  have := isFiniteMeasure_cellVol hL n
  have hF : IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) := isFold_move hL n
  have hk := fun s => isInvariant_arms (n := n) hv L hT m j s
  have hf := finite hv hL hT m j n
  have hl := measurable_level (n := n) z L
  rw [plain]
  have f' : BoseGas2D.Gas.Cut.IsFold (move L) volume (cellVol L n) (n ! : ℝ≥0∞) :=
    ⟨hF.mul,hF.measurable,hF.fold,hF.ne_zero,hF.ne_top⟩
  have k' (i) : BoseGas2D.Gas.Cut.IsInvariantKernel (move (n:=n) L) (armsKernel v L T m j i) :=
    ⟨(hk i).measurable,(hk i).inv⟩
  refine time_blocks (ω := fun g : Move n => projected z g.shift) (K := fun i => armsKernel v L T m j i) f' k' hl (fun g X => level_move z hL g X) hf
    (fun i k hi hk' => arms_comp hv L hT m j hi hk' rfl)
    hr ht (Nat.lt_succ_of_le hJ) ha ha1 hd hd1 hcap ?_ ?_ ?_
  · intro A b g hg hinv
    exact hcut A b g hg fun y σ u => hinv y ⟨σ,u⟩
  · change (∫⁻ A, P v L T m j n (j+1) A A ∂cellVol L n) ≠ ∞
    rw [← plain,diagonal_eq hv hL hT m j isWeight_one (fun _ => zero_le_one)]
    exact ENNReal.mul_ne_top hF.ne_top ENNReal.ofReal_ne_top
  · have h1 := rest_pair hv hL hT m j r hW
    have h2 := rest_pair hv hL hT m j r (hk (2*r)).measurable
    unfold P Block.mass at h1 h2
    unfold BoseGas2D.Gas.Block.mass
    rw [h1,h2,mul_left_comm]
    exact mul_le_mul_right hE _

end Bulk.Vector
