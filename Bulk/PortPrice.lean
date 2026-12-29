module

public import Bulk.PortSettle
public import Bulk.QuayBound

/-! # Combining endpoint and internal losses -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Port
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
open Quay
variable {π : Perm (Fin n)} {R₀ : ℝ}

lemma nine (hc : 6 ≤ c) (h₁ : 2*c ≤ u) (h₂ : 2*c ≤ y) :
    2*(fac (-u)*K) + 7*(fac (-y)*K) ≤ fac (-c)*K := by
  have he : 9 ≤ fac c := by
    have hm : 3 ≤ Real.exp (c/2) := by linarith [Real.add_one_le_exp (c/2)]
    have hh : 9 ≤ Real.exp c := by
      rw [show c = c/2+c/2 by ring,Real.exp_add]
      nlinarith
    simpa [fac] using ENNReal.ofReal_le_ofReal hh
  refine le_trans (add_le_add (mul_le_mul_right (mul_le_mul_left (fac_le.mpr
    (neg_le_neg h₁)) _) _) (mul_le_mul_right (mul_le_mul_left (fac_le.mpr (neg_le_neg h₂)) _) _)) ?_
  rw [← add_mul,show (2:ℝ≥0∞)+7=9 by norm_num]
  exact (mul_le_mul_left he _).trans_eq (by rw [← mul_assoc,fac_mul,show c + -(2*c) = -c by ring])

lemma estimate (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hr : R₀ ≤ R) (hx : 2*x ≤ y)
    (hd : Tide.trace hv hL hT (Dock.lost (n:=n) L R₀ b s y O (k+1)) ≤ fac (-u)*Surf.Z v L T n)
    (hm : ∀ᶠ j in atTop, Quay.sample hv hL T n j (Quay.many L R s O k x) ≤
      7*(fac (-η)*Surf.Z v L T n))
    (hc : 6 ≤ c) (h₁ : 2*c ≤ u) (h₂ : 2*c ≤ η) :
    ∀ᶠ j in atTop, Quay.sample hv hL T n j (loss L R b s x O k) ≤ fac (-c)*Surf.Z v L T n := by
  have ht := lift_cap hv hL hT (lost_meas L R₀ b s y O (k+1))
    (fun _ _ => by unfold Dock.lost;split <;>simp) hd
  filter_upwards [ht,hm] with j hd' hm'
  have hh := Quay.compare (j:=j) (T:=T) (n:=n) hv hL
    (fun π => (lost_meas L R₀ b s y O (k+1) π).comp (head_meas n j))
    (Port.split hr hx L b s O k)
  rw [fac,Real.exp_zero,ENNReal.ofReal_one,one_mul] at hh
  exact hh.trans ((add_le_add hd' hm').trans (nine hc h₁ h₂))

end Bulk.Port
