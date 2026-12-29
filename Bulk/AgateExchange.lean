module

public import Bulk.AgateMesh
public import Bulk.BrightCover

/-! # Uniform rate for all sufficiently large volumes and winding events -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}

variable [ThermalWindow] [Regime]

theorem exchange (hd : 0 < δ) (hd' : δ ≤ 1/100) (hR : 0 < R) :
    ∃ ξ L₀ t : ℝ, 0 < ξ ∧ 0 < L₀ ∧ 0 < t ∧ ∀ ρ T, 0 < ρ → 1/ρ < ξ → IsLow ρ T →
      ∀ (L : ℝ) (m n : ℕ) [NeZero n], L₀ ≤ L → ∀ gas : Matter ρ m,
        (∀ x, R/ρ < ‖x‖ → gas.core x = 0) →
        ρ*L^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*L^3 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ E, at_grid E gas.core L T m n (2^p-1)
          (t*L^3) (target δ n) := by
  obtain ⟨b,hb⟩ := exists_base
  obtain ⟨H,hH,hm⟩ := mesh hb hd hd' hR
  have hH0 := one_pos.trans_le hH
  have hl (i : Fin (b^2+1)) : H ≤ level H i := le_mul_of_one_le_left hH0.le (le_max_left _ _)
  choose φ χ t hφ hχ ht hmesh using fun i => hm _ (hl i)
  obtain ⟨a,_,ha'⟩ := Finset.exists_min_image Finset.univ φ Finset.univ_nonempty
  obtain ⟨d,_,hd1⟩ := Finset.exists_max_image Finset.univ χ Finset.univ_nonempty
  obtain ⟨e,_,he1⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
  refine ⟨φ a,max (χ d) (100*(b:ℝ)*H),t e,hφ a,lt_max_of_lt_left (hχ d),ht e,?_⟩
  intro ρ T hρ hρ1 hT L m n hn0 hL gas hg hn hn'
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hL0 := (hχ d).trans_le h1
  have hu : 1 ≤ energyScale ρ := (by norm_num : (1:ℝ) ≤ 256).trans energyUnit_ge
  obtain ⟨i,l,hk,hl,hu'⟩ := cover hb hH hu h2
  let k := b^l
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < b^l by omega)
  obtain ⟨s,rfl⟩ : ∃ s, L = k*s := ⟨L/k,by field_simp⟩
  have hs := pos_of_mul_pos_right hL0 hk0.le
  have hks : (k:ℝ)*s/(k:ℝ) = s := mul_div_cancel_left₀ _ hk0.ne'
  rw [hks] at hl hu'
  obtain ⟨p₀,hp₀⟩ := hmesh i ρ T hρ (hρ1.trans_le (ha' i (Finset.mem_univ _))) hT s m n k l
    rfl hk hs ((hd1 i (Finset.mem_univ _)).trans h1) hl hu' gas hg hn hn'

  exact ⟨p₀,fun p hp E => weaken (gas.rep hρ).measurable hT.1 (hp₀ p hp E)
    (mul_le_mul_of_nonneg_right (he1 i (Finset.mem_univ _)) (pow_nonneg hL0.le _))⟩

end Bulk.Agate
