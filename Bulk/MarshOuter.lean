module

public import Bulk.CaneMeasure
public import Bulk.RushRank

/-! # An exponential bound for the outer field of a collection of balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marsh
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}

lemma field_meas (L R : ℝ) (O : Fin m → Space) : Measurable (Cane.field L R O) :=
  (cloud_meas L R O).ennreal_toReal

lemma outer (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ b A C : ℝ, 1 ≤ b ∧ 0 < A ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T →
      critical*(√T)^3 ≤ d → ∀ᶠ L : ℝ in atTop,
        ∀ (n m : ℕ) (R : ℝ) (O : Fin m → Space), (n:ℝ) ≤ d*L^3 → A ≤ R*√d →
        Separated L R O →
        laplace v L T (2*(d*strength v/T)) (Cane.field L R O) n ≤
          fac (2*(d*strength v/T)*(C*(m*(d*R^3)))) * Surf.Z v L T n := by
  obtain ⟨b,A,C,hb,hA,hC,h⟩ := Current.bound hv hi (show 0 < 4 * strength v by positivity)
  refine ⟨b,A,256*C,hb,hA,by positivity,?_⟩
  intro d T hd hd' ht hc
  filter_upwards [h d T hd hd' ht hc] with L hL
  intro n m R O hn hr hO
  have hR := pos_of_mul_pos_left (hA.trans_le hr) (Real.sqrt_nonneg d)
  obtain ⟨ν,hν,hv',he⟩ := represent L hR O
  let f := fun x => Cane.field L R O x / 2
  have hm : Measurable f := (field_meas _ _ _).div_const _
  have h₀ (p) : 0 ≤ f p := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have h₁ (p) : f p ≤ 1 := by
    have hh := ENNReal.toReal_mono (by simp) (cloud_le hO hR p)
    unfold f Cane.field;exact (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).mpr (by simpa using hh)
  have ha (p) : ENNReal.ofReal (f p) ≤ ∫⁻ z, disk L (4*R) z p ∂ν := by
    rw [← he,field_val hO hR]
    exact ENNReal.ofReal_le_ofReal (div_le_self ENNReal.toReal_nonneg (by norm_num))
  have hh := hL n (4*R) hn (by linarith) ν f hm h₀ h₁ ha
  have ha' (P : Vec Space n) :
      4*strength v*d/T * (∑ i, f (P i)) = 2*(d*strength v/T) * ∑ i, Cane.field L R O (P i) := by
    unfold f;rw [← Finset.sum_div];ring
  unfold laplace at hh ⊢
  simp_rw [ha',hv'] at hh
  rw [show 4*strength v*d/T*(C*d*(4*R)^3*(m*2)) =
    2*(d*strength v/T)*(256*C*(m*(d*R^3))) by ring] at hh
  exact hh

end Bulk.Marsh
