module

public import Bulk.BasinCost
public import Bulk.CurrentConstants

/-! # Mesoscopic upper bounds at both radii and the doubled return -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

lemma controls (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) :
    ∃ b H D : ℝ, 1 ≤ b ∧ 0 < H ∧ 0 < D ∧
    ∀ d T : ℝ, 0 < d → b*d ≤ 1 → b*d ≤ T → critical*(√T)^3 ≤ d →
      ∀ᶠ L : ℝ in atTop, ∃ hL : 0 < L, ∃ hT : 0 < T, ∀ R : ℝ, 0 < R → H ≤ R*√d →
        let U := ENNReal.ofReal (D*(d*R^3))
        ENNReal.ofReal (64*(4*R)^3)*pheat L (2*(1/T)) 0 ≤ U ∧
        Cap hv hL (one_div_pos.mpr hT) (A*(d*(1/T))) R U ∧
        Cap hv hL (one_div_pos.mpr hT) (A*(d*(1/T))) (4*R) U := by
  obtain ⟨b,H,C,hb,hH,hC,h⟩ := Current.select_plan hv hi hA
  let D := 8192 + 64*C
  refine ⟨b,H,D,hb,hH,by unfold D;positivity,?_⟩
  intro d T hd hd' hT hc
  have ht := (hd.trans_le (le_mul_of_one_le_left hd.le hb)).trans_le hT
  filter_upwards [h d T hd hd' hT hc,Current.turns_bound ht hd hc 1] with L hL he
  obtain ⟨hL,hT,hs⟩ := hL
  refine ⟨hL,hT,?_⟩
  intro R hR hR'
  have hz : pheat L (2*(1/T)) 0 ≤ ENNReal.ofReal (2*d) := by
    refine le_trans (pheat_zero_anti hL (one_div_pos.mpr ht) (by linarith [one_div_pos.mpr ht])) ?_
    simpa [turns,hop_self] using he
  have get (r : ℝ) (hr : 0 < r) (h₀ : H ≤ r*√d) (h₁ : r ≤ 4*R) :
      Cap hv hL (one_div_pos.mpr hT) (A*(d*(1/T))) r (ENNReal.ofReal (D*(d*R^3))) := by
    obtain ⟨ε,k,u,B,hk⟩ := hs r h₀
    intro W hW hw hu n V hv' o
    refine (hk.local_bound hW hw hu n hv' o).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h₁ 3)
      (show 0 ≤ C*d by positivity)
    unfold D;linarith [show 0 ≤ d*R^3 by positivity]
  refine ⟨?_,get R hR hR' (by linarith),get (4*R) (by positivity) (by linarith) le_rfl⟩
  refine (mul_le_mul_right hz _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  unfold D
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ C*d*R^3 by positivity])

end Bulk.Dune
