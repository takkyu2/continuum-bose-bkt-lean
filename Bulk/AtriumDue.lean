module

public import Bulk.AtriumOffer

/-! # Integrated comparison summed over both sites -/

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


def volume (B : ℝ) := ENNReal.ofReal (B^3 * Spread.vol 1)

lemma integrate (hG : Grid g L B P) (f : Vertex g → Vertex g → ℝ≥0∞) :
    (∫⁻ z, ∑ u : Vertex g, ∑ w : Vertex g, window B P w z * f u w ∂Half.box L) =
      volume B * ∑ u, ∑ w, f u w := by
  have hm (u w) : Measurable (fun z => window B P w z * f u w) :=
    (measurable_window ..).mul measurable_const
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm i j),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [lintegral_finsetSum _ (fun w _ => hm u w),mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [lintegral_mul_const _ (measurable_window B P w),size hG]
  rfl

def charge (g : ℕ) [NeZero g] (n k j : ℕ) (h H b : ℝ) :=
  ENNReal.ofReal (loss n k j h H b) * (Fintype.card (Vertex g):ℝ≥0∞)

lemma sum_due (hh : Room L r b D G U₁ U₂ σ) (hD : 0 ≤ D)
    (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q (Arcade.limit D)) (l : ℕ)
    (hr : 0 < r) (hl : r ≤ L) (hH : 0 < H) (hm : m ≤ n) (E : Paths m j) :
    volume B * (∑ u : Vertex g, ∑ w : Vertex g, due F.toFit q B P l E G U₁ U₂ σ u w) ≤
      ENNReal.ofReal count * (∫⁻ z, moveMass ha v L h r s H l E G U₁ U₂ σ z ∂Half.box L) +
        charge g n k j h H b * ∑ π, Lane.mass ha v L h r s H l E G U₁ U₂ σ π := by
  rw [← integrate hG]
  refine le_trans (lintegral_mono (offer hh hD hG ht F l hr hl hH E)) ?_
  have hc := cost_meas L h r H b k E U₂
  rw [lintegral_add_right _ (hc.mul_const _),lintegral_mul_const _ hc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,charge,mul_assoc]
  exact add_le_add_right (mul_le_mul_left
    (total_cost (hr.trans_le hl) F.step F.sep hH hm r k E U₂) _) _

end Bulk.Atrium
