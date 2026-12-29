module

public import Bulk.AnchorSum

/-! # Physical cost of the strings after the grid limit -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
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
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}

lemma finite (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hR : 0 < R) (h : Separated L R O) (hk : 0 < k) (hn : n = r*(k+1)+p)
    (ht : 16*(2*(k*(1/T))) ≤ R^2) (he : Canal.rate D * Mast.cost ≤ Real.exp (-H))
    (ha : 0 ≤ α) (hx : α ≤ x)
    (hp : ∀ a ≤ n, Current.laplace v L T x (Cane.field L R O) a ≤ fac (x*B) * Surf.Z v L T a)
    (hz : ∀ i : ℕ, i+1 ≤ n → Shore.den v L T i / Shore.den v L T (i+1) ≤ Real.exp y) :
    Anchor.total α L (k*(1/T)) R D O r p (wrap L (lifted v L (1/T))) ≤
      (r ! : ℝ≥0∞) * (4 * (fac (α*B+(y*k-H)*r)*Surf.Z v L T n)) := by
  have hm : r+p ≤ n := by rw [hn,mul_add,mul_one];omega
  have he' : Mast.factor (2*(k*(1/T))) 0 = Mast.cost := by simp [Mast.factor,penalty,Mast.cost]
  have ha' : 0 ≤ α*Canal.rate D := mul_nonneg ha (Real.exp_pos _).le
  have hr := Mast.paid (t:=2*(k*(1/T))) (x:=α) hL (by positivity) hR ht le_rfl h ha'
    (Real.exp_pos (-H)).le (by rw [he',mul_assoc];exact (mul_le_mul_of_nonneg_left he ha).trans_eq (mul_comm _ _))
  have hh := total_bound hv hL hT (show 0 < k*(1/T) by positivity) ha O (Marsh.field_meas _ _ _)
    (fun _ => ENNReal.toReal_nonneg) ha hr (by rw [swap_far];exact hr) r p
  have hp' := Mast.small hv hL hT ha hx (hp _ hm)
  have hn' : r*k ≤ n := by rw [hn,mul_add];omega
  have hz' := Shore.den_cap hv hL hT hz n le_rfl (r*k) hn'
  rw [show n-r*k = r+p by rw [hn,mul_add,mul_one];omega] at hz'
  rw [← Mast.combine]
  exact hh.trans (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
    (hp'.trans (mul_le_mul_right (mul_le_mul_right hz' _) _)) _) _) _)

end Bulk.Quay
