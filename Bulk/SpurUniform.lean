module

public import Bulk.RelayMix
public import Bulk.SpurMix

/-! # A uniform probability of a successful cut between any two sites -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


open MeasureTheory BoseGas2D Bulk.Cubic Layers FlagMix
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p q c : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]


def CutBound (k : ℕ) [NeZero k] (M : ℕ) (p s : ℝ) : Prop :=
  ∀ w : Finset (Vertex k) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ V : Finset (Vertex k), ∑ F with V ⊆ F, w F ≤ ENNReal.ofReal ((p^4)^V.card) * ∑ F, w F) →
      ∀ x y : Vertex k, ENNReal.ofReal (s^2/4) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F (Spur.gain M s x y))

theorem cut_bound :
    ∃ (M : ℕ) (p s : ℝ) (k₀ : ℕ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ 0 < s ∧
      ∀ (k : ℕ) [NeZero k], k₀ ≤ k → CutBound k M p s := by
  obtain ⟨M,q,c,n₀,hM,hq,hc,h⟩ := Planar.exists_current_bounds (1/10) (by norm_num)
  let p := min (tiny*q/2) (1/16)
  have ht := tiny_pos
  have hp : 0 < p := by unfold p; positivity
  have hp8 : 2*p ≤ 1/8 := by linarith [show p ≤ 1/16 from min_le_right _ _]
  have hpq : 2*p ≤ tiny*q := by linarith [show p ≤ tiny*q/2 from min_le_left _ _]
  have hp1 : p < 1 := by linarith
  let s := 1/(2*ceiling (c/2))
  refine ⟨M+M,p,s,max 2 n₀,by omega,hp,hp1,by unfold s ceiling;positivity,
    fun k inst hk w hw hf x y => ?_⟩
  obtain ⟨hk2,hkn⟩ := max_le_iff.mp hk
  have hi : planarInput k M (c/2) q := by
    intro ν hν he x y
    rw [show 2 * (c/2) = c by ring]
    exact (h k hkn ν he).1 x y
  have hr := fun V => toReal_rare (by positivity : 0 ≤ p ^ 4) hw V (hf V)
  have hh : ∀ F, 0 ≤ (w F).toReal := fun _ => ENNReal.toReal_nonneg
  refine ofReal_mul_sum_le hw (by positivity) (le_sum_worstMean hp.le hp1.le le_rfl _
    (fun ν hν he => ?_) hh hr)
  let z : Ends k := fun b => if b then y else x
  have ha := (success z (by positivity) hq hpq he (half_pos hc) hi hk2).map
    (show (1/4:ℝ) ≤ 1/2 by norm_num) (fun _ hh => hh)
  rw [show s^2/4 = 1/2 * (s^2/2) by ring]
  refine ha.mean (by positivity) (fun _ => Spur.gain_nn) (fun m hm => ?_)
  rw [Spur.gain,if_pos (show s ≤ currentAffinity (M+M) m x y from hm)]

end Bulk.Relay
