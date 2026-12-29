module

public import Bulk.AgateArms
public import Bulk.GridLowerScales

/-! # Converting block depth to a volume threshold for conditioning -/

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

def at_grid (E : Event) (v : Space → ℝ≥0∞) (L T : ℝ) (m n J : ℕ) (R z : ℝ) :=
  Quartz.wins E L (gridKernel (ι := Fin n) (energy v L m) (1/T/((J:ℝ)+1)) J) R z

lemma weaken {E : Event} (hv : Measurable v) (hT : 0 < T)
    (h : at_grid E v L T m n J R z) (hu : r ≤ R) : at_grid E v L T m n J r z := by
  have hg := isDominated_gridKernel (ι:=Fin n) hv L (one_div_pos.mpr hT) m J
  have ht := mass_nn E L hg (fun _ => zero_le_one)
  exact fun h' => h (h'.trans (mul_le_mul_of_nonneg_left hu ht))

lemma scale (hb : Base b) (hp : 0 < p) (hH : 0 < H) :
    ∃ L₀ t : ℝ, 0 < L₀ ∧ 0 < t ∧ ∀ (k l : ℕ) (s : ℝ), b^l = k → 0 < s →
      s^2 ≤ 4*H → L₀ ≤ k*s → l ≠ 0 ∧ 1 ≤ p*2^l ∧ t*(k*s)^3 ≤ p/4*vol b l := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast ((by decide : 1 ≤ 24).trans hb.1)
  have hb0 := one_pos.trans_le hb1
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (1/p) (show (1:ℝ) < 2 by norm_num)
  let S := 4*H+1
  have hS : 0 < S := by unfold S;positivity
  refine ⟨(b:ℝ)^u*S+1,p/4/S^3,by positivity,by positivity,fun k l s hk hs hs' hL => ?_⟩
  have hsS : s ≤ S := by unfold S;nlinarith [sq_nonneg (s-1)]
  have hl : u < l := by
    by_contra! h
    have hk' : (k:ℝ) ≤ b^u := by rw [← hk,Nat.cast_pow];exact pow_le_pow_right₀ hb1 h
    linarith only [hL,mul_le_mul hk' hsS hs.le (by positivity)]
  refine ⟨by omega,?_,?_⟩
  · rw [div_lt_iff₀' hp] at hu
    exact hu.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl.le) hp.le)
  have hv : vol b l = (k:ℝ)^3 := by
    rw [vol,← hk,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hv,mul_pow,mul_comm ((k:ℝ)^3),← mul_assoc,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsS 3) (by positivity)

end Bulk.Agate
