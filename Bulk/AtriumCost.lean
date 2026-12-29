module

public import Bulk.AtriumHazard

/-! # A deterministic price for positions excluded by the exterior -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atrium
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}
open Dial
variable {D₁ κ₀ : ℝ}
open Arcade


def cost (L h r H b : ℝ) (k : ℕ) (E : Paths m j) (Y : Fin n → Space) (z : Space) :=
  (∑ i, Lagoon.disk L b (Y i) z) +
    ENNReal.ofReal H⁻¹ * ENNReal.ofReal (hazard L h r (k+1) z E)

lemma cost_meas (L h r H b : ℝ) (k : ℕ) (E : Paths m j) (Y : Fin n → Space) :
    Measurable (cost L h r H b k E Y) :=
  (Finset.measurable_sum _ fun _ _ =>
    Lagoon.inner_meas _ _ measurable_const measurable_id).add
    (measurable_const.mul (hazard_meas measurable_id measurable_const _ _ _ _).ennreal_ofReal)

lemma expensive (hH : 0 < H)
    (he : ¬(Clear L b z U₂ ∧ hazard L h r (k+1) z E ≤ H)) :
    1 ≤ cost L h r H b k E U₂ z := by
  unfold cost
  by_cases hc : Clear L b z U₂
  · have hn : H < hazard L h r (k+1) z E := lt_of_not_ge (fun h => he ⟨hc,h⟩)
    refine le_add_left (le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal hn.le) _))
    rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hH.ne',ENNReal.ofReal_one]
  unfold Clear at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  refine le_add_right (le_trans ?_ (single_le_sum (f:=fun i => Lagoon.disk L b (U₂ i) z)
    (fun _ _ => zero_le) (mem_univ i)))
  rw [Lagoon.disk,if_pos (show Shoal.Inside L b (U₂ i) z from hi)]

def loss (n k j : ℕ) (h H b : ℝ) :=
  (n:ℝ) * (64*b^3) + H⁻¹ * (n * (((k+1:ℕ):ℝ) * duration h j))

lemma total_cost (hL : 0 < L) (hh : 0 < h) (hb : 0 < b) (hH : 0 < H) (hm : m ≤ n)
    (r : ℝ) (k : ℕ) (E : Paths m j) (Y : Fin n → Space) :
    (∫⁻ z, cost L h r H b k E Y z ∂Half.box L) ≤ ENNReal.ofReal (loss n k j h H b) := by
  have hd := duration_pos hh j
  unfold cost loss
  rw [lintegral_add_left (by fun_prop),lintegral_finsetSum _ (fun i _ => by fun_prop),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,ENNReal.ofReal_mul (inv_nonneg.mpr hH.le),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (le_trans (sum_le_sum fun i _ => Lagoon.volume_inner hL hb (Y i)) ?_)
    (mul_le_mul_right ((hazard_mass hL hh r (k+1) E).trans (ENNReal.ofReal_le_ofReal ?_)) _)
  · simp [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)

end Bulk.Atrium
