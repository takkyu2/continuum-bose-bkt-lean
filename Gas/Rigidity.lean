module

public import Gas.Suppress
public import Gas.Free

/-! # Two-sided response at every twist in the fundamental square -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Gas.Disk

open Turn

variable {ρ L T : ℝ}

theorem rotated (ρ L T : ℝ) (n : ℕ) (z : Plane) (θ : ℝ) :
    twistedZ ρ L T n z θ = twistedZ ρ L T n (turn.symm z) θ := by
  rw [twist_eq,twist_eq]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  conv_lhs => rw [← (lifts n).tsum_eq]
  refine tsum_congr fun u => ?_
  have h : projected z (lifts n u) = projected (turn.symm z) u := by
    change projected z (fun i => ![-u i 1,u i 0]) = projected (WithLp.toLp 2 ![z 1,-z 0]) u
    simp [projected,Fin.sum_univ_two,add_comm]
  rw [weight,h]

theorem rescale (ρ L T : ℝ) (n : ℕ) (z : Plane) (θ : ℝ) :
    twistedZ ρ L T n z θ = twistedZ ρ L T n ((θ/(2*Real.pi)) • z) (2*Real.pi) := by
  rw [twist_eq,twist_eq]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => tsum_congr fun u => ?_)
  have h : 2*Real.pi * projected ((θ/(2*Real.pi)) • z) u = θ * projected z u := by
    have hπ := Real.pi_pos
    simp only [projected,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_two]
    field_simp
  rw [h]

theorem choose_axis (z : Plane) (θ : ℝ) (hz : ∀ i, |θ * z i| ≤ Real.pi) :
    ∃ w : Plane, |w 0| ≤ 1/2 ∧ ‖z‖ ^ 2 * θ ^ 2 ≤ 8 * Real.pi ^ 2 * (w 0)^2 ∧
      ∀ ρ L T n, twistedZ ρ L T n z θ = twistedZ ρ L T n w (2*Real.pi) := by
  have hπ := Real.pi_pos
  let v := (θ/(2*Real.pi)) • z
  have he (i : Fin 2) : v i = θ * z i / (2*Real.pi) := by
    dsimp [v,PiLp.smul_apply]; ring
  have h (i : Fin 2) : |v i| ≤ 1/2 := by
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi),div_le_iff₀ (by positivity)]
    linarith [hz i]
  have hn : ‖z‖ ^ 2 * θ ^ 2 = 4*Real.pi^2*((v 0)^2+(v 1)^2) := by
    simp only [he,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
    field_simp
    ring
  rcases le_total ((v 1)^2) ((v 0)^2) with h₁|h₁
  · refine ⟨v,h 0,?_,fun ρ L T n => rescale ρ L T n z θ⟩
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg Real.pi)]
  · refine ⟨turn.symm v,h 1,?_,fun ρ L T n =>
      (rescale ρ L T n z θ).trans (rotated ρ L T n v _)⟩
    change _ ≤ 8 * Real.pi ^ 2 * (v 1)^2
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg Real.pi)]

theorem rigid (Θ : ℝ) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
        ∀ (z : Plane) (θ : ℝ), (∀ i, |θ * z i| ≤ Real.pi) →
          a * ρ * ‖z‖ ^ 2 * θ ^ 2 ≤
            -T * Real.log ((twistedZ ρ L T (n+1) z θ).re / (partitionFunction (disk ρ) L T (n+1) 0).re) := by
  letI : ThermalWindow := ⟨Θ⟩
  obtain ⟨ξ,hξ,h⟩ := Phase.one_direction
  have hπ := Real.pi_pos
  refine ⟨1+4/ξ, ξ/(512*Real.pi^2), le_add_of_nonneg_right (by positivity), by positivity,
    fun ρ hρ₀ T ht => ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hρ4 : 4 < ξ * ρ := by rw [mul_comm, ← div_lt_iff₀ hξ]; linarith
  let b : ℕ := ⌊ξ * ρ / 2⌋₊
  have hb' : ξ * ρ / 4 ≤ (b : ℝ) := by
    have hfloor : ξ * ρ / 2 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hb : 1 ≤ b := by
    have : 1 ≤ (b : ℝ) := by linarith
    exact_mod_cast this
  have hB : (b : ℝ) / ρ < ξ := by
    rw [div_lt_iff₀ hρ]
    have : (b : ℝ) ≤ ξ * ρ / 2 := Nat.floor_le (by positivity)
    linarith
  have hT := ht.1
  obtain ⟨L₀,hL₀,H⟩ := h b hb ρ T hρ hB (low_of_le hT ht.2)
  refine ⟨L₀,hL₀,fun n L hl hn hn' z θ hz => ?_⟩
  obtain ⟨w,hw,hw',he⟩ := choose_axis z θ hz
  have hL := hL₀.trans_le hl
  have hp := partition_pos hρ1 hL hT (n+1)
  have he' := H L n hl hn hn' w hw
  rw [← he] at he'
  have hx := Real.log_le_log (div_pos (all_angles hρ1 hL hT (n+1) z θ).1 hp)
    ((div_le_iff₀ hp).mpr he')
  rw [Real.log_exp] at hx
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hT.le))
  calc _ = ξ * ρ / (512*Real.pi^2) * (‖z‖^2*θ^2) := by ring
    _ ≤ ξ * ρ / (512*Real.pi^2) * (8 * Real.pi ^ 2 * (w 0)^2) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = (ξ * ρ / 4) * ((w 0)^2/16) := by field_simp; ring
    _ ≤ b * ((w 0)^2/16) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = _ := by field_simp

end BoseGas2D.Gas.Disk
