module

public import Bulk.SurfSum

/-! # A uniform bound at bounded thermal density and small thermal interaction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology Fugacity AddOne
variable {h q ξ η u w r₀ M y : ℝ} {P : ℕ → ℝ}

def fraction (x : ℝ) (n : ℕ) := max 0 (1-critical*x^3/n)

lemma window (hD : 0 < D) (he : 0 < ε) (he1 : ε < 1) :
    ∃ δ K M s : ℝ, 0 < δ ∧ 1 ≤ K ∧ 1 ≤ M ∧ 0 < s ∧
    ∀ (v : Space → ℝ≥0∞) (L : ℝ) (n : ℕ), IsRepulsive v → strength v ≤ δ →
    K ≤ L → M ≤ (n:ℝ) → (n:ℝ) ≤ D*L^3 →
    (∑ i ∈ range (n+1), Real.exp (s*i) * partZ 0 L (n-i)) ≤
      Real.exp (s*((fraction L n + 5*ε)*n)) * partZ v L n := by
  have hx := critical_pos
  obtain ⟨s,hs,h⟩ := two_caps hD (mul_pos (sub_pos.mpr he1) hx)
    (mul_lt_of_lt_one_left hx (by linarith)) he
  obtain ⟨K₀,h₀⟩ := eventually_atTop.mp h
  obtain ⟨M,hM,hM'⟩ := absorb (mul_pos hs he)
  obtain ⟨δ,K,hδ,hK,hu⟩ := Warm.pressure D (mul_pos hs he)
  refine ⟨δ,max K K₀,max M (1/ε),s,hδ,hK.trans (le_max_left _ _),hM.trans (le_max_left _ _),
    hs,fun v L n hv hi hl hn hn' => ?_⟩
  obtain ⟨hL,hL'⟩ := max_le_iff.mp hl
  obtain ⟨hn,hε⟩ := max_le_iff.mp hn
  have hh := one_pos.trans_le (hK.trans hL)
  have hc (j : ℕ) (hj : j < n) := h₀ L hL' j ((Nat.cast_le.mpr hj).trans hn')
  have hl' (j : ℕ) (hj : j < n) (hj' : ((j+1:ℕ):ℝ) ≤ (1-ε)*(critical*L^3)) :
      step (partZ 0 L) j ≤ Real.exp (-s) := (hc j hj).2 (by rwa [mul_assoc])
  refine (sum_bound hs he he1.le (partZ_pos Warm.zero_legal hh)
    (fun j hj => (hc j hj).1) hl' (by positivity) ((div_le_iff₀' he).mp hε) (hM' _ hn)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hu v L n hv hL hi hn') (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  unfold fraction
  congr 2
  ring

lemma units (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    realZ v L T n = partZ (Normal.scaled v (Real.sqrt T)) (Real.sqrt T*L) n := by
  have hb := Real.sqrt_pos.mpr hT
  have h := Dilate.partition hb hv (Normal.scaled_legal hv hb)
    (Normal.scaled_law hb v) hL hT n 0
  rw [Real.sq_sqrt hT.le,div_self hT.ne'] at h
  exact congrArg Complex.re h.symm

lemma scaled_zero (b : ℝ) : Normal.scaled 0 b = 0 := by ext; simp [Normal.scaled]

end Bulk.Surf
