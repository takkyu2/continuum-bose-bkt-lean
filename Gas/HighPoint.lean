module

public import Gas.HighGrid
public import Gas.HighRigid
public import Gas.HighIntegral

/-! # Uniform zero-sector mass down to arbitrary positive temperatures -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Disk

open MeasureTheory Fourier
variable {ρ L T B : ℝ} {n m : ℕ}

def front (a : ℝ) := (Real.pi/(a*area) + 1) / Real.exp (-1)

lemma front_pos {a : ℝ} (ha : 0 < a) : 0 < front a := by
  have := area_pos
  unfold front
  positivity

lemma peak_solve {a P N Q : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hP : 0 < P) (hN : 0 < N) (hl : B ≤ P*N^2)
    (h : P^2 * (area * (Real.exp (-1) * Q)) ≤ P^2 * (Real.pi/(a*B)) + (N^2)⁻¹ * (P*area)) :
    Q ≤ front a / B := by
  have hΩ := area_pos
  have h₀ : (N^2)⁻¹ ≤ P/B := by
    rwa [← one_div,div_le_div_iff₀ (by positivity) hB,one_mul]
  apply (mul_le_mul_iff_right₀ (show 0 < P^2*area*Real.exp (-1) by positivity)).mp
  calc _ = P^2 * (area*(Real.exp (-1)*Q)) := by ring
    _ ≤ P^2 * (Real.pi/(a*B)) + P/B * (P*area) :=
      h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ (by positivity)))
    _ = _ := by unfold front; field_simp

lemma zero_upper {a : ℝ} (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hn : 0 < n)
    (hl : ρ*L^2/2 ≤ n) (ha : 0 < a)
    (hu : ∀ᵐ z ∂square, phi ρ L T n z ≤ bell (a*(ρ/T)) z + ((n:ℝ)^2)⁻¹) :
    windProb ρ L T n 0 ≤ front a / (ρ/T) := by
  have hρp := one_pos.trans_le hρ
  have hB : 0 < ρ/T := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  let m := ⌊√(ρ/T)/n⌋₊
  have hm : (m:ℝ)*n ≤ √(ρ/T) :=
    (le_div_iff₀ hn').mp (Nat.floor_le (by positivity))
  have hm' : √(ρ/T) < ((m:ℝ)+1)*n := (div_lt_iff₀ hn').mp (Nat.lt_floor_add_one _)
  have hP : (ρ/T) ≤ (Fintype.card (Mesh m):ℝ)*(n:ℝ)^2 := by
    rw [mesh_card,← mul_pow]
    exact (Real.sqrt_le_iff.mp hm'.le).2
  exact peak_solve ha hB (by rw [mesh_card]; positivity) hn' hP
    (average_bound (sites n m) (mul_pos ha hB) (integrable_prob hρ hL hT n) hu
      (sites_inj hn m) (sites_lower hρ hL hT hn hl hm))

theorem uniform_winding_upper (Θ : ℝ) :
    ∃ ρ₀ C L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < C ∧ 0 < L₀ ∧
    ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
      ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤
        C * (T/ρ) * Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)/(8 * (ρ/T)))) := by
  obtain ⟨ρ₀,a,L₀,hρ₀,ha,hL₀,h⟩ := high_rigid Θ
  refine ⟨ρ₀,front a,L₀,hρ₀,front_pos ha,hL₀,fun ρ hρ' T ht n L hl hn hn' w => ?_⟩
  have hρ := hρ₀.trans hρ'
  have hρp := one_pos.trans_le hρ
  have hL := hL₀.trans_le hl
  have hT := ht.1
  have hu := high_phi hρ hL hT (h ρ hρ' T ht n L hl hn hn')
  have hz := zero_upper hρ hL hT (Nat.succ_pos n) (by simpa using hn) ha
    (by push_cast;exact hu)
  rw [div_eq_mul_inv (front a),inv_div] at hz
  refine (winding_gaussian hρ hL hT (Nat.succ_pos n) w).2.trans ?_
  rw [mul_comm _ (windProb _ _ _ _ _)]
  have hc := front_pos ha
  refine mul_le_mul hz (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
  exact tail_sq hρp hL hT (Nat.succ_pos n) (by simpa using hn') w

end BoseGas2D.Gas.Disk
