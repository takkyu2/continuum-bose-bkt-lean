module

public import Gas.Correction
public import Gas.HotLength
public import Gas.Cycles

/-! # All high-temperature diagnostics at the improved threshold -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace BoseGas2D.Gas.Disk

lemma combined {ρ T : ℝ} (hρ : 1 ≤ ρ) (hT : 0 < T)
    {R D b : ℝ} (hR : 1 < R) (hD : 0 < D) (hb : 0 < b)
    (hr : ∀ L : ℝ, 1 ≤ L → ∀ m j N : ℕ, (N : ℝ) ≤ R * ρ * L ^ 2 → ∀ i ≤ N,
      torusPart (disk ρ) L T m j (N-i) ≤ ENNReal.ofReal (D * Real.exp (-b * i)) *
        torusPart (disk ρ) L T m j N) :
    ∃ r c C : ℝ, 1 < r ∧ 0 < c ∧ 0 < C ∧
      (∀ k, ∃ A : ℝ, ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n+1:ℕ):ℝ) ≤ r*ρ*L^2 →
        spatialMoment ρ L T n k ≤ A) ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
        ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ r*ρ*L^2 →
        correlationLength ρ L T n ≤ C ∧ tagMean ρ L T n (fun k => Real.exp (c*k)) ≤ C ∧
        ∀ d : ℕ, (d:ℝ)*Real.exp (c*d) * boseMean ρ L T (n+1)
          (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1:ℕ):ℝ)*C := by
  obtain ⟨K,a,hK,ha,h⟩ := high_of_ratio (one_pos.trans_le hρ) hT hD hb hr
  obtain ⟨C,hC,hb'⟩ := Tag.moment hρ hT hD hb hr
  let A (k : ℕ) := K * ∫ y : Plane, ‖y‖^k * Real.exp (-a * ‖y‖)
  let r := min R 2
  have H (k n : ℕ) (L : ℝ) (hL : 1 ≤ L) (hn : ((n+1:ℕ):ℝ) ≤ r*ρ*L^2) :
      spatialMoment ρ L T n k ≤ A k := by
    have hn' : ((n+1:ℕ):ℝ) ≤ R*ρ*L^2 :=
      hn.trans (by have : r ≤ R := min_le_left _ _; gcongr)
    refine moment_dominated hρ (one_pos.trans_le hL) hT hK ha (fun y => ?_) k
    simpa only [row,zero_add] using ((h n L hL hn').2.2.2 0 y).2.2
  let s := Bath.step ρ T
  have hs : 0 < s := Bath.step_pos (one_pos.trans_le hρ) hT
  refine ⟨r,b/2,max C √(A 2/(4*s)),lt_min hR (by norm_num),half_pos hb,
    lt_max_of_lt_left hC, fun k => ⟨A k,H k⟩,fun n L hL hge hle => ?_⟩
  have hn : ((n+1:ℕ):ℝ) ≤ R*ρ*L^2 := hle.trans (by have : r ≤ R := min_le_left _ _; gcongr)
  have hn' : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2 := hle.trans (by have : r ≤ 2 := min_le_right _ _; gcongr)
  have ht := (hb' n L hL hge hn).trans (le_max_left C √(A 2/(4*s)))
  refine ⟨le_max_of_le_right ?_, ht,fun d => (Tag.event hρ (one_pos.trans_le hL) hT n d
    (half_pos hb).le).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))⟩
  have hl : s ≤ spatialMoment ρ L T n 0 := moment_lower hρ hL hT hge hn'
  have hpos := hs.trans_le hl
  have h₂ := H 2 n L hL hle
  apply Real.sqrt_le_sqrt
  exact (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 4 * spatialMoment ρ L T n 0)).trans
    (div_le_div_of_nonneg_left ((moment_nonneg hρ (one_pos.trans_le hL) hT n 2).trans h₂)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by norm_num)))

theorem normal_diagnostics {ρ T : ℝ} (hρ : Real.exp 32 ≤ ρ)
    (h : 4*Real.pi*ρ/(Real.log ρ - Real.log (Real.log ρ) + Real.log 4) ≤ T) :
    ∃ r c C : ℝ, 1 < r ∧ 0 < c ∧ 0 < C ∧
      (∀ k, ∃ A : ℝ, ∀ (n : ℕ) (L : ℝ), 1 ≤ L → ((n+1:ℕ):ℝ) ≤ r*ρ*L^2 →
        spatialMoment ρ L T n k ≤ A) ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
        ρ/2*L^2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ r*ρ*L^2 →
        correlationLength ρ L T n ≤ C ∧ tagMean ρ L T n (fun k => Real.exp (c*k)) ≤ C ∧
        ∀ d : ℕ, (d:ℝ)*Real.exp (c*d) * boseMean ρ L T (n+1)
          (fun π _ => if ∃ i, d ≤ (orbit π i).card then 1 else 0) ≤ ((n+1:ℕ):ℝ)*C := by
  have hρ0 := (Real.exp_pos _).trans_le hρ
  obtain ⟨H,hH,he,hs⟩ := renewal_temperature_cutoff hρ
  have hHT := he.trans h
  obtain ⟨R,A,b,hR,hA,hb,hr⟩ := full_ratio hρ0 hH hHT hs
  exact combined ((Real.one_le_exp (by norm_num)).trans hρ) (hH.trans_le hHT) hR hA hb hr

end BoseGas2D.Gas.Disk
