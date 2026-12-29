module

public import Gas.PhysicalTag

/-! # The number of annuli available inside a real, continuously variable radius -/

public section
open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Seam
open Planar

variable {R D : ℝ}

theorem select (hD : 0 < D) (hR : 1 ≤ R) (hr : (2*D+2048)^2 ≤ R) :
    ∃ s d : ℕ, 1 ≤ s ∧ 8*Planar.scale (s-1) < d ∧ 2*d*D ≤ R ∧ (d : ℝ) ≤ R ∧
      1+Real.log R ≤ (1 + 4*Real.log 2048)*s := by
  let W : ℝ := Real.log 2048
  have hw : 0 < W := Real.log_pos (by norm_num)
  have hR0 : 0 < R := one_pos.trans_le hR
  have hr' : 2*D+2048 ≤ √R := Real.le_sqrt_of_sq_le hr
  have hw' : W ≤ Real.log (√R) :=
    Real.log_le_log (by norm_num) (by linarith)
  let s := ⌊Real.log (√R) / W⌋₊
  have hs : 1 ≤ s := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hw).mpr hw')
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hh : (s:ℝ)*W ≤ Real.log (√R) := (le_div_iff₀ hw).mp (Nat.floor_le (by
    have := hw.trans_le hw'; positivity))
  have hu : Real.log (√R) < ((s:ℝ)+1)*W := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have hd : ((2048:ℕ)^s : ℕ) ≤ (√R : ℝ) := by
    push_cast
    have he := Real.exp_le_exp.mpr hh
    unfold W at he
    rwa [Real.exp_log (by positivity : 0 < √R), Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2048)] at he
  have hx := Real.sq_sqrt hR0.le
  refine ⟨s,2048^s,hs,?_,?_,hd.trans (by nlinarith [Real.one_le_sqrt.mpr hR]),?_⟩
  · have he : (2048:ℕ)^s = 2048^(s-1)*2048 := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    rw [Planar.scale_eq,he]
    have : 0 < 2048^(s-1) := by positivity
    omega
  · calc
      _ = ((2048^s:ℕ):ℝ)*(2*D) := by ring
      _ ≤ √R * √R := mul_le_mul hd (by linarith) (by positivity) (by positivity)
      _ = R := by rw [← sq,hx]
  · rw [Real.log_sqrt hR0.le] at hu
    change 1+Real.log R ≤ (1+4*W)*s
    nlinarith [mul_le_mul_of_nonneg_right hs' hw.le]

end BoseGas2D.Gas.Seam

namespace BoseGas2D.Gas.Disk

open Seam in
theorem long_cycles (Θ : ℝ) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ c : ℝ, 0 < L₀ ∧ 0 < c ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ*L^2/2 ≤ n+1 → (n+1 : ℝ) ≤ 2*ρ*L^2 →
          ∀ R : ℝ, 1 ≤ R → R ≤ L →
            c * √(1 + Real.log R) ≤ tagMean ρ L T n (fun i => min (i:ℝ) R) := by
  obtain ⟨ρ₀,D,hρ₀,hD,h⟩ := scales Θ
  refine ⟨ρ₀,hρ₀,fun ρ hρ T ht => ?_⟩
  obtain ⟨L₀,c,hL₀,hc,hc'⟩ := h ρ hρ T ht
  have hw : 0 < Real.log 2048 := Real.log_pos (by norm_num)
  refine ⟨L₀,min (1 / (2*D+2048)) (c / √(1+4*Real.log 2048)),hL₀,
    by positivity, fun n L hL hn hN R hR hr => ?_⟩
  have hρ1 := hρ₀.trans hρ
  have hL' := hL₀.trans_le hL
  rcases le_total ((2*D+2048)^2) R with hhi | hlo
  · obtain ⟨s,d,hs,hl,hd,hd',hu⟩ := Seam.select hD hR hhi
    refine le_trans ?_ ((hc' n L hL hn hN s d hs hl (hd.trans hr)).trans
      (avg_mono hρ1 hL' ht.1 n hd'))
    refine (mul_le_mul (min_le_right _ _) (Real.sqrt_le_sqrt hu)
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity)]
    have : 0 < √(1 + 4*Real.log 2048) := by positivity
    field_simp
  · have hx : √(1+Real.log R) ≤ 2*D+2048 := Real.sqrt_le_iff.mpr
      ⟨by positivity,by linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le hR)]⟩
    refine le_trans ?_ (avg_pos hρ1 hL' ht.1 n hR)
    exact (mul_le_mul (min_le_left _ _) hx (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (one_div_mul_cancel (by positivity))

end BoseGas2D.Gas.Disk
