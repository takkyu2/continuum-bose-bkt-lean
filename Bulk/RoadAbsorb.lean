module

public import Bulk.RoadAverage

/-! # Bounding the loss relative to the actual mesh mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


lemma lower (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    ∀ᶠ j in atTop, Surf.Z v L T n ≤ 2*sample hv hL T n j (fun _ _ => 1) := by
  have hp : 0 < Surf.Z v L T n := ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)
  have ht : Tendsto (fun j => 2*sample hv hL T n j (fun _ _ => 1)) atTop
      (𝓝 (2*Surf.Z v L T n)) := ENNReal.Tendsto.const_mul (Quay.unit hv hL hT n) (Or.inr (by norm_num))
  have h : Surf.Z v L T n < 2*Surf.Z v L T n := by
    conv_lhs => rw [← one_mul (Surf.Z ..)]
    rw [ENNReal.mul_lt_mul_iff_left hp.ne' (show Surf.Z v L T n ≠ ∞ from ENNReal.ofReal_ne_top)]
    norm_num
  exact (ht.eventually (lt_mem_nhds h)).mono fun _ h => le_of_lt h

lemma absorb {c : ℝ} {B : ℝ≥0∞} (hm : 0 < m) (hc : m*(M+10) ≤ c)
    (hl : U ≤ fac (-(m*(M+10)))*V + K) (hk : K ≤ 5*(fac (-c)*B)) (hb : B ≤ 2*V) :
    U ≤ fac (-(m*M))*V := by
  have he : fac (-c) ≤ fac (-(m*(M+10))) := fac_le.mpr (neg_le_neg hc)
  have hx : (11:ℝ≥0∞) ≤ fac (m*10) := by
    have hj : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    exact (show (11:ℝ≥0∞) = ENNReal.ofReal 11 by norm_num).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (m*10)]))
  refine hl.trans ((add_le_add le_rfl (hk.trans
    (mul_le_mul_right ((mul_le_mul_left he _).trans (mul_le_mul_right hb _)) _))).trans ?_)
  calc
    _ = 11*(fac (-(m*(M+10)))*V) := by ring
    _ ≤ fac (m*10)*(fac (-(m*(M+10)))*V) := mul_le_mul_left hx _
    _ = _ := by rw [← mul_assoc,fac_mul];congr 2;ring

end Bulk.Road
