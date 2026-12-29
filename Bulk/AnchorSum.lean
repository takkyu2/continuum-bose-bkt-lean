module

public import Bulk.AnchorPrice
public import Bulk.AnchorBits

/-! # One convergent bound for the string removal cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology

lemma total_limit (hv : IsRepulsive v) (hL : 0 < L) (hb : 0 < b) (ht : 0 < t)
    (α R D : ℝ) (O : Fin m → Space) (r p : ℕ) :
    Tendsto (fun j => total α L t R D O r p (wrap L (meshMap hv hL b (r+p) j)))
      atTop (𝓝 (total α L t R D O r p (wrap L (lifted v L b)))) :=
  ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
    (tendsto_finsetSum _ fun τ _ => pay_limit hv hL hb ht R D O τ)
    (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast p.factorial_ne_zero))))
    (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))

lemma total_bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ht : 0 < t)
    (ha : 0 ≤ α) {D u : ℝ} (O : Fin m → Space)
    {f : Space → ℝ} (hf : Measurable f) (hf' : ∀ z, 0 ≤ f z) (hx : 0 ≤ x)
    (hp : Hull.Paid (α * Canal.rate D) u x L (2*t) (Keel.test (Mast.Far L R 0 O)) f)
    (hq : Hull.Paid (α * Canal.rate D) u x L (2*t)
      (Keel.flip (Keel.test (Mast.Far L R 0 O))) f) (r p : ℕ) :
    total α L t R D O r p (wrap L (lifted v L (1/T))) ≤
      (r ! : ℝ≥0∞) * (2*(ENNReal.ofReal u ^ r * Current.laplace v L T x f (r+p))) := by
  refine le_trans (mul_le_mul_right (mul_le_mul_right
    (price hv hL (one_div_pos.mpr hT) ht R D O r p) _) _) ?_
  rw [mul_left_comm ((p ! : ℝ≥0∞)⁻¹),← mul_assoc,← mul_pow,← ENNReal.ofReal_mul ha,
    Keel.both,mul_add,mul_add,two_mul (ENNReal.ofReal u ^ r * Current.laplace v L T x f (r+p)),mul_add]
  exact add_le_add (Hull.price hv hL hT hf hf' hx hp r p) (Hull.price hv hL hT hf hf' hx hq r p)

end Bulk.Anchor
