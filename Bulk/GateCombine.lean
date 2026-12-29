module

public import Bulk.GateLoss

/-! # Combining the two uniform exponential losses -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gate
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


lemma combine {c : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hb : 0 < b) (hl : b ≤ L) (hH : 0 < H)
    (ho : Cane.Separated L A O) (ha : 0 < A) (hr : 3*r ≤ 2*A)
    (hs : 2*R+s ≤ 2*A) (hu : 0 ≤ s) (hx : 2*(M*D) ≤ H*N)
    (hd : 0 < d)
    (h₁ : ∀ᶠ j in atTop, sample hv hL T n j
      (bad L (tick T j) A b M D O (k+1)) ≤
        4*(fac (-(2*strength v*Pier.size m d T)) * Surf.Z v L T n))
    (h₂ : ∀ᶠ j in atTop, sample hv hL T n j (Port.loss L R b s (2*N) O k) ≤
      fac (-(c*Pier.size m d T))*Surf.Z v L T n) :
    ∀ᶠ j in atTop, sample hv hL T n j
      (miss L (tick T j) R A r s H b N D O (k+1)) ≤
        5*(fac (-(min (2*strength v) c*Pier.size m d T))*Surf.Z v L T n) := by
  filter_upwards [h₁,h₂] with j he hf
  refine (losses hv hL (tick_pos hT j) hb hl hH ho ha hr hs hu hx T k n j).trans
    ((add_le_add he hf).trans ?_)
  have h₀ : 0 ≤ Pier.size m d T := by unfold Pier.size;positivity
  rw [show (5:ℝ≥0∞)=4+1 by norm_num,add_mul,one_mul]
  refine add_le_add (mul_le_mul_right (mul_le_mul_left (fac_le.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) h₀))) _) _)
    (mul_le_mul_left (fac_le.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ..) h₀))) _)

end Bulk.Gate
