module

public import Bulk.DenseLevel

/-! # Counting the populated boxes and testing functions in a subregion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

theorem all_cost (hw : 0 < ω) (hu : 0 < u) : ∃ H : ℝ, 1 ≤ H ∧
    ∀ {L ρ : ℝ} {m n k : ℕ} [NeZero k] {v : Space → ℝ≥0∞},
    0 < L → 0 < ρ → 1/ρ < small H → KernelTest v ρ ω m → 1 ≤ L/k →
    ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => Set.univ) f →
      (256*u) * (∫ X in cells (Fin n) L,
        Local.charge L (ρ*(L/k)^3/8) (H*(ρ*(L/k)^3)) k X * f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy v L m) f := by
  let c := scaleCost ω u
  have hc : 0 < c := cost_pos hw hu
  have hc' : c ≤ 1 := min_le_left _ _
  let H := 256/c
  have hH : 1 ≤ H := (le_div_iff₀ hc).mpr (by linarith)
  refine ⟨H,hH,fun {L ρ m n k} _ {v} hL hρ hb hv hs f hf => ?_⟩
  obtain ⟨t,ht,ht',he,hl⟩ := level hw hu (one_pos.trans_le hH) hρ hb
  have h := hl L m v hL hv
  have heq : scaleCost ω u * H = 256 := show c*(256/c) = 256 by field_simp
  rw [heq] at h
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine h.all hL (by positivity) ht ht' hs ?_ (by positivity) (FieldBound.isNice_of_isTrial hf)
  rw [← he]
  exact le_of_eq (by ring)

lemma cells_cap {t : ℝ} {k : ℕ} (hs : 1 ≤ L/k)
    (he : H*ρ*t^3 = 1458) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ s : ℕ, 0 < s ∧ (s:ℝ)^2 ≤ 4 * H * ρ * (L/k)^3 ∧ 1458 * (L/k)^3 ≤ (s:ℝ)^2*t^3 := by
  have hr : 1 ≤ H*ρ := by
    have h : H*ρ = 1458/t^3 := (eq_div_iff (by positivity)).mpr he
    rw [h,le_div_iff₀ (by positivity)]
    linarith [pow_le_one₀ ht.le ht' (n:=3)]
  let x := H * ρ * (L / k) ^ 3
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hs)
  have hx0 : 0 < x := one_pos.trans_le hx
  have hx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  let s := ⌈√x⌉₊
  have hs : x ≤ (s : ℝ) ^ 2 := by
    simpa [Real.sq_sqrt hx0.le] using pow_le_pow_left₀ (Real.sqrt_nonneg x) (Nat.le_ceil (√x)) 2
  have hs' : (s : ℝ) ≤ 2 * √x := by
    unfold s
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg x)]
  refine ⟨s, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hx0.le]
    unfold x; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
    rw [← he]
    unfold x
    exact le_of_eq (by ring)

end Bulk.Dense
