module

public import Bulk.ChannelLoopRow

/-! # Total pair and external bills for a reference cycle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.ChannelLoop
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {ν : Measure Space} [SigmaFinite ν] {m n i k r l : ℕ}
    {A : Ker μ} {F : S → S → ℝ≥0∞} {U V : ℝ≥0∞}

namespace Source

variable (D : Source μ ν) {E C : ℝ≥0∞}


variable {a b : Fin (n+1)} {u v : ℝ} {cost : S → S → ℝ}

theorem pairs (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    (hf : Measurable (Function.uncurry cost)) (hs : ∀ X Y, cost X Y = cost Y X)
    (hnn : ∀ X Y, 0 ≤ cost X Y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : D.charge (fun X Y => ENNReal.ofReal (cost X Y)) * (E*C^11) ≤ ENNReal.ofReal u)
    (hd : D.remote (fun X Y => ENNReal.ofReal (cost X Y)) * (E^2*C^11) ≤ ENNReal.ofReal v) :
    (∫⁻ X, D.law (n+1) X * ENNReal.ofReal (BoseGas2D.Gas.pairSum cost X)
      ∂Measure.pi fun _ => μ) ≤
    Brook.zed D.mat r * ENNReal.ofReal (2⁻¹ * ((n+1:ℕ)*((n+1:ℕ)*v+2*u))) := by
  have hm : Measurable (Function.uncurry fun X Y => ENNReal.ofReal (cost X Y)) :=
    hf.ennreal_ofReal
  rw [← D.mass hn (by omega)]
  refine Brook.pairs_bound (D.law_meas (n+1)) hf hnn (price u v)
    (fun _ _ => ?_) (fun i => (price_sum u v i).le) ?_
  · unfold price;split <;> split <;>linarith
  intro a b he
  rw [D.mass hn (by omega)]
  exact D.per_pair h hr hn hm (fun _ _ => congrArg _ (hs _ _)) hu hv hc hd he

theorem external (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    {P : S → ℝ} (hf : Measurable P) (hp : ∀ X, 0 ≤ P X)
    (hc : (∫⁻ x, D.weightSum x * ENNReal.ofReal (P x) ∂μ) * (E*C^11) ≤ ENNReal.ofReal u) :
    (∫⁻ X, D.law (n+1) X * ENNReal.ofReal (∑ i, P (X i)) ∂Measure.pi fun _ => μ) ≤
      Brook.zed D.mat r * ((n+1:ℕ)*ENNReal.ofReal u) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp _),mul_sum]
  erw [lintegral_finsetSum _ (fun i _ => (D.law_meas _).mul
    (hf.ennreal_ofReal.comp (measurable_pi_apply i)))]
  refine (sum_le_sum (fun i _ => (D.one_marked h hr hn i hf.ennreal_ofReal).trans
    (show _ ≤ ENNReal.ofReal u * Brook.zed D.mat r by
      rw [← mul_assoc];exact mul_le_mul_left hc _))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

end Source

end Bulk.ChannelLoop
