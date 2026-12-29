module

public import Bulk.BasinEarlier
public import Bulk.BasinScale

/-! # Numerical conditions sufficient for a lower particle count -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}
open Rivulet

variable {r C D A u α : ℝ}

structure Cost (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (q i : ℕ) (s ε x a b r D C A α u : ℝ) : Prop where
  radius : 0 < r
  scale : 0 < D
  sum : 0 < C
  ratio : 0 < α
  goal : 0 < u
  lower : 1 ≤ b
  upper : x ≤ A
  weight : a * ((i*q:ℕ):ℝ) = b
  error : 3*D*Real.exp (2*A) ≤ C
  margin : α*(u+ε*C) ≤ 1/2
  payment : 2⁻¹ * ((i*q:ℕ) * (1/T * Brook.bill s T v (i*q))) ≤ b
  invoice : expense (i*q) s T v = ENNReal.ofReal (α*b/r)
  rent : charge i (i*q) a b ≤ fac (4*b)
  refund : 2*(D*r) ≤ Real.exp (4*b)
  returnCost : ENNReal.ofReal (64*(4*Brook.radius s)^3)*pheat L (2*(1/T)) 0 ≤ ENNReal.ofReal (D*r)
  small : Cap hv hL (one_div_pos.mpr hT) x (Brook.radius s) (ENNReal.ofReal (D*r))
  large : Cap hv hL (one_div_pos.mpr hT) x (4*Brook.radius s) (ENNReal.ofReal (D*r))

lemma charge_budget (w : Shape v L T s ε o q i)
    (c : Cost w.valid w.period w.temperature q i s ε x a b r D C A α u) :
    expense (i*q) s T v * (ENNReal.ofReal (u*r) + ENNReal.ofReal ε * ENNReal.ofReal (C*r)) +
      charge i (i*q) a b * (ENNReal.ofReal (D*r)*fac (-(8*a*(i*q:ℕ)))) ≤
        ENNReal.ofReal b := by
  have hb := zero_lt_one.trans_le c.lower
  rw [c.invoice,mul_assoc (8:ℝ),c.weight]
  exact budget c.radius hb c.ratio c.sum c.goal w.small c.margin
    (price_scale c.scale c.radius c.rent c.refund c.lower)

end Bulk.Basin
