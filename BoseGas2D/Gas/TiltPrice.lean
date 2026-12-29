-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for the high-density unit disk project on Lean 4.36.0.
module

public import BoseGas2D.Gas.LowDefs
import Gas.AllField
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.TiltPriceSum

/-!
# The price of a logarithmic tilt
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The distance of two boxes on the torus, in units of the side. -/
def boxDist {k : ℕ} (c c' : Fin 2 → ZMod k) : ℕ := Finset.univ.sup fun i => (c i - c' i).valMinAbs.natAbs

/-- **Logarithmic tilt.** There is a smooth periodic function `f` with the values `F` on the box `c` and `0`
on the box `c'`, `F ≈ λ log(1 + dist)`, such that the field `|∇f|²` together with a field of the order `u`
on the two boxes changes the free energy by at most the order `1 + λ² log(1 + dist)`. -/
def Disk.TiltControl (ρ T u A C K L₁ : ℝ) : Prop :=
  ∀ (L : ℝ) (k : ℕ) (c c' : Fin 2 → ZMod k) (lam : ℝ), L₁ ≤ L → 0 < k →
        K ≤ (L / k) ^ 2 * u → (L / k) ^ 2 * u ≤ 4 * K → 0 < lam → lam ≤ 1 / A →
          ∃ (f : Plane → ℝ) (F : ℝ), ContDiff ℝ 3 f ∧ (∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) ∧
            lam * Real.log (1 + boxDist c c') - A * lam ≤ F ∧ 0 ≤ F ∧
            (∀ x, boxOf L k x = c → f x = F) ∧ (∀ x, boxOf L k x = c' → f x = 0) ∧
            ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
              fieldTrace (disk ρ) L T m n (fun X => ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2 +
                  u * boxCount L k {c, c'} X) ≤
                Real.exp (C * (ρ / T) * (1 + lam ^ 2 * Real.log (1 + boxDist c c'))) *
                  fieldTrace (disk ρ) L T m n 0

theorem Disk.tilt_of_field {ρ T u C₀ K La : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (hu : 0 < u) (hC₀ : 0 < C₀) (hK1 : 1 ≤ K) (hLa : 0 < La)
    (h : ∀ (L : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k)), La ≤ L → 1 ≤ m →
      (n : ℝ) ≤ 4 * ρ * L ^ 2 → K ≤ (L / k) ^ 2 * u → B.Nonempty →
      fieldTrace (disk ρ) L T m n (fun X => 2 * u * boxCount L k B X) ≤
        Real.exp (C₀ * u / T * (ρ * B.card * (L / k) ^ 2)) * fieldTrace (disk ρ) L T m n 0) :
    TiltControl ρ T u 30 (C₀ * (4 * K + 1280)) K La := by
  intro L k c c' lam hL hk hK hK4 hlam hlam1
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hLa.trans_le hL
  refine ⟨TiltPrice.tilt L lam (boxDist c c') c,
    lam * TiltPrice.cutoff (TiltPrice.level (boxDist c c')) 1, TiltPrice.contDiff_tilt _ _ _ _,
    TiltPrice.tilt_periodic hL0 _ _ _, ?_, mul_nonneg hlam.le (TiltPrice.cutoff_nonneg _ _),
    fun x hx => TiltPrice.tilt_of_mem _ _ _ _ hx, fun x hx => TiltPrice.tilt_of_far _ _ _ ?_,
    fun m n hm hn => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (TiltPrice.cutoff_one_ge (TiltPrice.level (boxDist c c'))) hlam.le
    unfold TiltPrice.level at h1 ⊢
    linarith
  · rw [hx, TiltPrice.sep_comm]
    exact le_rfl
  · exact TiltPrice.tilt_price (measurable_disk ρ) hL0 hT hρ hu hC₀ hK1 hK hK4 hlam hlam1 m n _ c c'
      fun B hB => h L m n k B hL hm hn hK hB

theorem Disk.any_tilt {ρ T u : ℝ} (hρ1 : 1 ≤ ρ) (hT : 0 < T) (hu1 : 256 ≤ u) (hTu : T ≤ u) :
    ∃ A C K : ℝ, 0 < A ∧ 0 < C ∧ 1 ≤ K ∧
      ∃ L₁ : ℝ, 0 < L₁ ∧ TiltControl ρ T u A C K L₁ := by
  obtain ⟨C₀, K, hC₀, hK1, h⟩ := any_field hρ1 hT hu1 hTu
  exact ⟨30,C₀ * (4*K+1280),K,by norm_num,by positivity,hK1,1,one_pos,
    tilt_of_field (one_pos.trans_le hρ1) hT (hT.trans_le hTu) hC₀ hK1 one_pos
      fun L m n k _ B hL => h L m n k B (one_pos.trans_le hL)⟩

theorem Disk.uniform_tilt [ThermalWindow] (Kmin : ℝ) :
    ∃ Ct K ξ : ℝ, 0 < Ct ∧ 1 ≤ K ∧ Kmin ≤ K ∧ 0 < ξ ∧ ∀ ρ T, 0 < ρ → 1/ρ < ξ → IsLow ρ T →
      TiltControl ρ T energyUnit 30 Ct K 1 := by
  obtain ⟨C₀,K₀,ξ,hC₀,hK₀,hξ,h⟩ := exists_field_bound 2 zero_le_two
  let K := max K₀ Kmin
  have hK := hK₀.trans (le_max_left K₀ Kmin)
  refine ⟨C₀*(4*K+1280),K,ξ,by positivity,hK,le_max_right _ _,hξ,fun ρ T hρ hξρ ht => ?_⟩
  have hL := h ρ T hρ hξρ ht
  exact tilt_of_field hρ ht.1 energyUnit_pos hC₀ hK one_pos
    (fun L m n k _ B hLa' hm hn hl =>
      hL L m n k B hLa' hm hn (NeZero.pos k) ((le_max_left _ _).trans hl))

end BoseGas2D.Gas
