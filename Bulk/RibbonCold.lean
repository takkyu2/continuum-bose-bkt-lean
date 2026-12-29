module

public import Bulk.RibbonCompact

/-! # Join the sparse-sample estimate to the low-temperature midpoint bound -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon

open Half
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {ε L T D R : ℝ} {n : ℕ}

lemma cold_scales (hR : 1 ≤ R) (hL : 0 < L) (hT : 0 < T) (hD : 0 < D)
    (hd : D^3 = ((n+1:ℕ):ℝ)/L^3)
    (hy : R^3 ≤ ratio n L T) (hn : R^3 ≤ ((n+1:ℕ):ℝ))
    (hi : ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ (1/R)^3) :
    R*T ≤ D^2 ∧ R*(D*strength v) ≤ 1 ∧ R ≤ D*L := by
  have hp := one_pos.trans_le hR
  have he : (D*L)^3 = ((n+1:ℕ):ℝ) := by
    rw [mul_pow,hd,div_mul_cancel₀ _ (by positivity)]
  have hf : R * Real.sqrt T ≤ D := by
    apply le_of_mul_le_mul_right _ hL
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [he,mul_assoc,mul_pow]
    exact (le_div_iff₀ (by positivity : 0 < (Real.sqrt T*L)^3)).mp hy
  have hw := pow_le_pow_left₀ (by positivity) hf 2
  rw [mul_pow,Real.sq_sqrt hT.le] at hw
  have hg : D * strength v ≤ 1/R := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rwa [mul_pow,hd]
  refine ⟨(mul_le_mul_of_nonneg_right (le_self_pow₀ hR (by decide : (2:ℕ) ≠ 0)) hT.le).trans hw,
    (le_div_iff₀' hp).mp hg,?_⟩
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) (hn.trans_eq he.symm)

lemma cold_window (he : 0 < ε) : ∃ b, Enclosed ε (Set.Ici b) := by
  obtain ⟨R,hR,h⟩ := convex_upper (half_pos he)
  have hp := one_pos.trans_le hR
  refine ⟨max (R^3) (critical/(ε/2)),(1/R)^3,R^3,by positivity,one_le_pow₀ hR,?_⟩
  intro v L T n hv hL hT hi hn hy f hf hg
  obtain ⟨hy,hz⟩ := max_le_iff.mp (Set.mem_Ici.mp hy)
  let D := (((n+1:ℕ):ℝ)/L^3) ^ (((3:ℕ):ℝ)⁻¹)
  have hD : 0 < D := by unfold D; positivity
  have hd : D^3 = ((n+1:ℕ):ℝ)/L^3 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  obtain ⟨ht,hi',hl⟩ := cold_scales hR hL hT hD hd hy hn hi
  have hN : D^3 * L^3 = ((n+1:ℕ):ℝ) := by rw [hd,div_mul_cancel₀ _ (by positivity)]
  have h₁ := h v D L T n hv hD hL hT ht hi' hl (by rw [hN]; linarith) (by rw [mul_assoc,hN]; linarith)
    f hf.zero (fun _ _ => hf.slope) hg
  have hr := ratio_pos hL hT n
  have hx : 1 ≤ escapedPart (ratio n L T) + ε/2 := by
    unfold escapedPart
    have he' : min (ratio n L T) critical / ratio n L T ≤ ε/2 :=
      (div_le_iff₀ hr).mpr ((min_le_right _ _).trans ((div_le_iff₀' (half_pos he)).mp hz))
    linarith
  have h₂ := primitive_le hf (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (escaped_unit hr) (half_pos he).le hx
  exact h₁.trans ((add_le_add h₂ le_rfl).trans_eq (by ring))

end Bulk.Ribbon
