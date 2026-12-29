module

public import Bulk.AgateScale
public import Bulk.PinnedFrom
public import Bulk.PinnedLimit

/-! # Passing the implication to the continuous kernel via a closed disjunction -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Agate
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Block Route Glow Bright Pinned
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b u l : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D R B a F κ ξ A : ℝ}
open Limit

lemma closed_from (m₀ : ℕ) (E : Event) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ P ≥ p₀, at_grid E v L T m n (2^P-1) R z) :
    let K := planeKernel (ι := Fin n) v L (1/T)
    mass E L K (fun _ => 1)*z ≤ mass E L K same ∨
      mass E L K (fun _ => 1)*R ≤ mass Set.univ L K (fun _ => 1) := by
  have ht := one_div_pos.mpr hT
  let F := fun K : Tag.Kernel n => max (mass E L K same - mass E L K (fun _ => 1)*z)
    (mass Set.univ L K (fun _ => 1) - mass E L K (fun _ => 1)*R)
  have hp : 0 ≤ F (planeKernel v L (1/T)) := by
    refine LimitLower.nonneg_of_dyadic_from m₀ hv.measurable L ht (F := F) ?_ ?_
    · intro Ks K hK hl
      have he := tends E hL ht (fun _ => 1) hK hl
      exact ((tends E hL ht same hK hl).sub (he.mul_const z)).max
        ((tends Set.univ hL ht (fun _ => 1) hK hl).sub (he.mul_const R))
    intro m hm
    obtain ⟨q,hq⟩ := h m hm
    refine ⟨q,fun p hp => ?_⟩
    unfold F
    rw [le_max_iff,sub_nonneg,sub_nonneg]
    exact or_iff_not_imp_right.mpr fun ht => hq p hp (le_of_not_ge ht)
  simpa only [F,le_max_iff,sub_nonneg] using hp

lemma normalized (m₀ : ℕ) (E : Event) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ P ≥ p₀, at_grid E v L T m n (2^P-1) R z)
    (hE : 1 < prob E v L T n * R) :
    prob E v L T n * z ≤ value E v L T (n:=n) same := by
  have hz := Tag.partition_pos hv hL hT n
  rcases closed_from m₀ E hv hL hT h with h₁|h₂
  · rw [prob,value_eq,value_eq,div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hz.le
  apply False.elim (not_le.mpr hE ?_)
  rw [← prob_all hv hL hT n,prob,prob,value_eq,value_eq,div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hz.le

end Bulk.Agate
