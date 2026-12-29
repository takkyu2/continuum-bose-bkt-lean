module

public import Bulk.BasinCost
public import Bulk.CurrentScale

/-! # The integer number of legs at the healing length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ}

structure Span (δ H ε Λ : ℝ) : Prop where
  slope : 0 < δ
  loss : 0 < ε
  one : 1 ≤ Λ
  size : H ≤ √Λ
  pay : Brook.G^2 ≤ δ*Λ
  far : 1 ≤ (ε*Inlet.unit)*Λ

theorem span_exists (hδ : 0 < δ) (he : 0 < ε) (H : ℝ) : ∃ Λ, Span δ H ε Λ := by
  let Λ := max (max 1 (H^2)) (max (Brook.G^2/δ) (1/(ε*Inlet.unit)))
  have h₁ : 1 ≤ Λ := le_max_of_le_left (le_max_left _ _)
  have h₂ : H^2 ≤ Λ := le_max_of_le_left (le_max_right _ _)
  have h₃ : Brook.G^2/δ ≤ Λ := le_max_of_le_right (le_max_left _ _)
  have h₄ : 1/(ε*Inlet.unit) ≤ Λ := le_max_of_le_right (le_max_right _ _)
  refine ⟨Λ,hδ,he,h₁,?_,?_,?_⟩
  · exact (le_abs_self H).trans ((Real.sqrt_sq_eq_abs H) ▸ Real.sqrt_le_sqrt h₂)
  · rw [mul_comm]; exact (div_le_iff₀ hδ).mp h₃
  rw [mul_comm (ε*_)]
  exact (div_le_iff₀ (mul_pos he unit_pos)).mp h₄

structure Size (d T Λ s : ℝ) (q : ℕ) : Prop where
  density : 0 < d
  above : d ≤ T
  one : 1 ≤ Λ
  legs : 0 < q
  time : s = q*(1/T)
  low : Λ ≤ s*d
  high : s*d ≤ 2*Λ

theorem choose_size (hd : 0 < d) (hT : d ≤ T) (h : 1 ≤ Λ) :
    ∃ q s, Size d T Λ s q := by
  have hp := zero_lt_one.trans_le h
  have h' := div_le_self hd.le h
  obtain ⟨q,hq,h₀,h₁⟩ := Current.steps (div_pos hd hp) (hd.trans_le hT) (h'.trans hT)
  refine ⟨q,q*(1/T),hd,hT,h,hq,rfl,?_,?_⟩
  · rw [show q*(1/T)*d = q*(d/Λ*(1/T))*Λ by field_simp <;> ring]
    exact le_mul_of_one_le_left hp.le h₀
  · rw [show q*(1/T)*d = q*(d/Λ*(1/T))*Λ by field_simp <;> ring]
    exact mul_le_mul_of_nonneg_right h₁ hp.le

end Bulk.Dune
