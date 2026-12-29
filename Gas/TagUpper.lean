module

public import Gas.TagTransfer
import all Gas.CycleSplit
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.LoopBoundsHeat
import BoseGas2D.Gas.LoopBoundsChain
import BoseGas2D.Gas.LegsBasic

/-! # A free cycle bound, with the exact interacting partition function of the complement -/

public section
open MeasureTheory Equiv
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tag
open Disk LoopBounds

variable {ρ T L : ℝ} {k : ℕ}

theorem drop {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ}
    (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (h0 : ∀ w w', 0 ≤ E w w') (hs : ∀ w w', E w w' = E w' w) (n k : ℕ) :
    cycleTerm ν M E n k ≤
      (∫⁻ u, links M (finRotate k) u ∂Measure.pi fun _ => ν) * part ν M E n := by
  have hm : Measurable fun v : Fin n → S => (∑ σ : Perm (Fin n), links M σ v) *
      ENNReal.ofReal (Real.exp (-pairSum E v)) :=
    (Finset.measurable_fun_sum _ fun σ _ => measurable_links hM σ).mul
      ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  unfold cycleTerm part
  rw [mul_left_comm _ (n ! : ℝ≥0∞)⁻¹, ← lintegral_const_mul _ hm]
  refine mul_le_mul_right (lintegral_mono fun v => ?_) _
  rw [mul_left_comm _ (∑ σ : Perm (Fin n), links M σ v),← lintegral_mul_const _
    (measurable_links hM _)]
  refine mul_le_mul_right (lintegral_mono fun u => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_))) _) _
  rw [pairSum_sum_elim hs]
  exact (le_add_of_nonneg_right (pairSum_nonneg h0 _)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _))

theorem heat_bound (hL : 1 ≤ L) (hT : 0 < T) {t : ℝ} (ht : 1 / T ≤ t) :
    pheat L t 0 ≤ ENNReal.ofReal (4 * (T + 1)) := by
  have hL0 := one_pos.trans_le hL
  have ht0 := (one_div_pos.mpr hT).trans_le ht
  refine (pheat_zero_le' hL0 ht0).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := one_le_pow₀ hL (n := 2)
  have h2 := one_div_le_one_div_of_le (one_div_pos.mpr hT) ht
  simp only [one_div,inv_inv] at h2
  exact mul_le_mul_of_nonneg_left (add_le_add h2 (inv_le_one_of_one_le₀ h1)) (by norm_num)

theorem upper (ρ : ℝ) (hL : 1 ≤ L) (hT : 0 < T) (m j n : ℕ) (hk : 1 ≤ k) :
    term ρ L T m j n k ≤ ENNReal.ofReal (L ^ 2 * (4 * (T + 1))) *
      torusPart (disk ρ) L T m j n := by
  have hL0 := one_pos.trans_le hL
  let h := 1 / T / (j + 1 : ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : (j : ℝ) * h + h = 1 / T := by
    rw [← add_one_mul]
    unfold h; field_simp
  let M := blockKernel (hop L h) (m := j + 1)
  have hM : Measurable (Function.uncurry M) := measurable_blockKernel _ _
  have h := drop (ν := cellLegs L j) hM (measurable_legEnergy (measurable_disk ρ) L h m j)
    (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m) n k
  rw [cycle_mass hL0 hh hk, ht] at h
  unfold term torusPart
  rw [legKernel_eq_blockKernel hL0 hh]
  refine h.trans (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right (heat_bound hL hT (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast hk))) _

/-- A deterministic bound on the sum suffices at every mesh. -/
theorem by_series (hρ : 1 ≤ ρ) (hL : 1 ≤ L) (hT : 0 < T) {n : ℕ}
    {a f : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hf : ∀ k, 0 ≤ f k)
    (hr : ∀ m j k : ℕ, 1 ≤ k → k ≤ n+1 →
      torusPart (disk ρ) L T m j (n+1-k) ≤ ENNReal.ofReal (a k) *
        torusPart (disk ρ) L T m j (n+1))
    {C : ℝ} (hC : 0 ≤ C)
    (hs : L^2 * (4 * (T+1)) * (∑ i ∈ Finset.range (n+1), f (i+1) * a (i+1)) ≤
      ((n+1 : ℕ) : ℝ) * C) :
    tagMean ρ L T n f ≤ C := by
  refine mean_le hρ (one_pos.trans_le hL) hT hf hC fun m j => ?_
  let P := torusPart (disk ρ) L T m j
  let D := L ^ 2 * (4 * (T+1))
  have hD : 0 ≤ D := by unfold D; positivity
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (hf (i+1)) (ha (i+1))), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] at he
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_left he (P (n+1)))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := hr m j (i+1) (by omega) (Finset.mem_range.mp hi)
  rw [Nat.add_sub_add_right] at hh
  have hx := (upper ρ hL hT m j (n-i) (Nat.succ_pos i)).trans (mul_le_mul_right hh _)
  refine (mul_le_mul_right hx _).trans_eq ?_
  rw [ENNReal.ofReal_mul (hf _)]
  unfold D P
  ring

end BoseGas2D.Gas.Tag
