module

public import Bulk.CabinSame

/-! # Uniform small contact as the density decreases -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cabin
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Haven
variable [Fintype ι] [DecidableEq ι] {X Y : ι → Space} {G : SimpleGraph ι} {q : ℝ}


lemma small_cube {M : ℝ} (hm : 0 < M) (he : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {d t u : ℝ}, 0 < d → d ≤ d₀ → 0 < t → t*d ≤ 1 →
      u^3 ≤ M*d^2 → u*√t ≤ ε := by
  refine ⟨(ε^3/M)^2,by positivity,?_⟩
  intro d t u hd hd' ht ht' hu
  have he' : √d ≤ ε^3/M := (Real.sqrt_le_iff.mpr ⟨by positivity,hd'⟩)
  have h₁ : √d * √t ≤ 1 := by
    rw [← Real.sqrt_mul hd.le,Real.sqrt_le_one]
    rwa [mul_comm]
  have h₂ : d^2 * (√t)^3 ≤ √d := by
    calc
      _ = √d*(√d * √t)^3 := by
        rw [mul_pow,← mul_assoc,← pow_succ',show (3:ℕ)+1 = 2*2 by rfl,pow_mul,Real.sq_sqrt hd.le]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h₁ (n:=3)) (Real.sqrt_nonneg d)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (√t)^3)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₂ hm.le).trans (by
    rw [mul_comm];exact (le_div_iff₀ hm).mp he')

lemma thermal_cube (hT : 0 < T) (hd : 0 < d) (hB : 0 < B)
    (ht : (√T)^3 ≤ B*d) : T^3 ≤ B^2*d^2 := by
  have he := pow_le_pow_left₀ (by positivity) ht 2
  rwa [← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt hT.le,mul_pow] at he

lemma spacing_cube (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (he : δ ≤ d*b^3) :
    (1/b^2)^3 ≤ (1/δ)^2*d^2 := by
  have h₁ : 1/b^3 ≤ 1/δ * d := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) hδ,one_mul]
    exact he
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow] at h₂
  convert h₂ using 1
  ring

end Bulk.Cabin
