module

public import Bulk.BasinTangent

/-! # Removing the negative tilt by cancellation in the original measure -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

lemma remove (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hf : Measurable f) (h₀ : ∀ p, 0 ≤ f p)
    (h : ENNReal.ofReal x * total v L (1/T) (reduce a f) n ≤
      mean L (fun P : Vec Space n => reading f P * weight v L (1/T) (reduce a f) P)) :
    fac (a*x) * total v L (1/T) (reduce a f) n ≤ Surf.Z v L T n := by
  let c := fac (a*x) * ENNReal.ofReal a
  have hm := weight_meas hv hL (one_div_pos.mpr hT) (red_meas hf a) n
  have he : Measurable fun P : Vec Space n => symHeat v L (1/T) P P :=
    (measurable_symHeat hv hL (one_div_pos.mpr hT)).comp (measurable_id.prodMk measurable_id)
  have hz : mean L (fun P : Vec Space n => symHeat v L (1/T) P P) = Surf.Z v L T n := by
    simpa only [mean,one_mul] using Reef.stop_branch hv hL hT n 1
  have ht := total_finite hv hL hT (red_le ha h₀) ENNReal.one_ne_top n
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (fac_fin _) ENNReal.ofReal_ne_top
  apply (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=x)) ht))).mp
  refine le_trans (add_le_add le_rfl (mul_le_mul_right h _)) ?_
  have hp : Measurable fun P : Vec Space n => reading f P * weight v L (1/T) (reduce a f) P :=
    (reading_meas hf n).mul hm
  rw [← mean_weight,← hz,← mean_const L _ hm,← mean_const L _ hp,
    ← mean_const L _ hm,← mean_const L _ (hm.const_mul _),← mean_add L (hm.const_mul _),
    ← mean_add L he]
  exact mul_le_mul_right (lintegral_mono (tangent_weight v L (1/T) ha hx h₀)) _

end Bulk.Basin
