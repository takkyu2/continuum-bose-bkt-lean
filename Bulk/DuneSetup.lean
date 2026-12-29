module

public import Bulk.DuneMargins
public import Bulk.DuneCap

/-! # All costs for the selected tilt and cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def Ceilings (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (A H d D : ℝ) :=
  ∀ R : ℝ, 0 < R → H ≤ R*√d →
    let U := ENNReal.ofReal (D*(d*R^3))
    ENNReal.ofReal (64*(4*R)^3)*pheat L (2*(1/T)) 0 ≤ U ∧
    Cap hv hL (one_div_pos.mpr hT) (A*(d*(1/T))) R U ∧
    Cap hv hL (one_div_pos.mpr hT) (A*(d*(1/T))) (4*R) U

lemma setup (ha : 0 < A) (hi : 0 < strength v) (w : Size d T Λ s q) (e : Length d T θ i)
    (c : Margins v δ H A D C u ε Λ θ)
    (ht : (√T)^3 ≤ θ^2*d)
    (h : Ceilings hv hL hT A H d D) :
    Cost hv hL hT q i s ε (A*(d*(1/T))) (δ*(d*(1/T))) (δ*(d*(1/T))*(i*q:ℕ))
      (particles d s) D C A (tariff v δ) u := by
  obtain ⟨h₁,h₂,h₃⟩ := h _ w.radius_pos (w.large c.span)
  have he := wage c.span w i
  refine ⟨w.mass,c.scale,c.sum,tariff_pos hi c.span.slope,c.goal,?_,?_,rfl,c.error,c.margin,
    w.payment e hi c.small c.one ht c.fee,w.invoice c.span.slope _ _,rent w c.span i,
    refund w e c.scale c.cap he,h₁,h₂,h₃⟩
  · have h₀ : (1:ℝ) ≤ i := by exact_mod_cast (by have := e.long;omega : 1 ≤ i)
    exact (one_le_mul_of_one_le_of_one_le h₀ G_sq).trans he
  apply mul_le_of_le_one_right ha.le
  rw [← mul_div_assoc,mul_one]
  exact (div_le_one w.temp).mpr w.above

lemma low_crit (c : Margins v δ H A D C u ε Λ θ)
    (hd : 0 < d) (ht : (√T)^3 ≤ θ^2*d) :
    critical*(√T)^3 ≤ d/4 := by
  have h := c.small
  have h' := c.one
  have hh := ht.trans (mul_le_mul_of_nonneg_right (show θ^2 ≤ θ by nlinarith) hd.le)
  linarith [mul_le_mul_of_nonneg_left hh critical_pos.le,mul_le_mul_of_nonneg_right c.cold hd.le]

end Bulk.Dune
