module

public import Bulk.LocalFine
public import Bulk.LocalAllowance

/-! # A density-independent local energy estimate for an arbitrary target -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk

open MeasureTheory Finset Classical
open scoped ENNReal


/-- A region of B boxes may hold B.card * s² particles before it incurs
the linear energy cost. Here s² is a capacity, not the number of bins. -/
def BoxCost (v : Space → ℝ≥0∞) (L : ℝ) (m k s : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  ∀ (B : Finset (Fin 3 → ZMod k)) (D : Set Space), (∀ x ∈ D, boxOf L k x ∈ B) →
    ∀ f : (Fin n → Space) → ℝ, IsTrial L (fun _ => D) f →
      c * (n - B.card * s ^ 2 : ℝ) * (∫ X in cells (Fin n) L, f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy v L m) f

namespace Local

variable {w : Space → ℝ≥0∞} {r A ρ d H L : ℝ} {k : ℕ} [NeZero k]

theorem capacity (t : Window w r) (hw : Measurable w) (he : ∀ x, w (-x) = w x)
    (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 1 ≤ H * ρ) (hL : 0 < L)
    (hA : 0 < A) (hb : A * r ^ 2 ≤ 1) (hd : 0 < d) (hd' : 2/d ≤ t.δ)
    (hb' : (d+1)^3 * (A*ρ/t.η+1) ≤ H*ρ) (h : 1 ≤ (L / k) ^ 2) :
    ∃ s : ℕ, 0 < s ∧ (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 3 ∧
      ∀ m, 1 ≤ m → ∀ n, BoxCost (scaled w ρ) L m k s (A/16) n := by
  have hρ₀ := one_pos.trans_le hρ
  have hη := t.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 1 ≤ L / k := by
    nlinarith [div_pos hL hk]
  let x := H * ρ * (L / k) ^ 3
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ha)
  have hx0 : 0 < x := one_pos.trans_le hx
  have hx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  let s := ⌈√x⌉₊
  have hs : x ≤ (s : ℝ) ^ 2 := by
    simpa [Real.sq_sqrt hx0.le] using pow_le_pow_left₀ (Real.sqrt_nonneg x) (Nat.le_ceil (√x)) 2
  have hs' : (s : ℝ) ≤ 2 * √x := by
    unfold s
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg x)]
  refine ⟨s, Nat.ceil_pos.mpr (by positivity), ?_, fun m hm n B D hD f hf =>
    price t hw he hA hb hρ hm hL hd hd' B ?_ D hD hf⟩
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hx0.le]
    unfold x; ring
  calc
    _ ≤ B.card * ((d+1)^3 * (L/k)^3) * (A*ρ/t.η+1) :=
      mul_le_mul_of_nonneg_right (mesh_size hd ha B) (by positivity)
    _ = B.card * ((d+1)^3 * (A*ρ/t.η+1) * (L/k)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb'
      (by positivity : 0 ≤ (L/k)^3)).trans hs) (Nat.cast_nonneg _)

theorem scale (hw : Measurable w) (he : ∀ x, w (-x) = w x) (t : Window w r)
    {u D : ℝ} (hu : 0 < u) (hbound : ∀ q, q ≤ D → 16 * q * u * r ^ 2 ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ H, 0 < H → c*H ≤ D →
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ, 0 < ρ → 1 / ρ < ε → ∀ (L : ℝ) (k : ℕ) [NeZero k],
      0 < L → 1 ≤ (L / k) ^ 2 → ∃ s : ℕ, 0 < s ∧
        (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 3 ∧
          ∀ m, 1 ≤ m → ∀ n, BoxCost (scaled w ρ) L m k s (c * H * u) n := by
  obtain ⟨d,c,hd,hgap,hc,hc',hpay⟩ := allowance t hu
  refine ⟨c,hc,hc',fun H hH hD' => ?_⟩
  obtain ⟨ε,hε,hb⟩ := budget t hu hH hd hc hpay
  refine ⟨ε,hε,fun ρ hρ hρ' L k _ hL h => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hb ρ hρ hρ'
  have a := capacity t hw he h₁ hH h₂ hL (by positivity) (hbound _ hD') hd hgap h₃ h
  rwa [show 16 * (c * H) * u / 16 = c * H * u by ring] at a

end Local

end Bulk
