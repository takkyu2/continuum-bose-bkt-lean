module

public import Bulk.DockLoss

/-! # Nested balls and the common exponent -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

lemma shrinks (h : Separated L R O) (hr : R₀ ≤ R) : Separated L R₀ O := fun p =>
  (sum_le_sum (fun j _ => disk_mono (by linarith : 4*R₀ ≤ 4*R) L (O j) p)).trans (h p)

lemma log_bound (hi : 0 < strength v) (hk : 0 < k) (h : k*(1/T)*d ≤ 1) :
    16*(d*strength v/T)*k ≤ 16*strength v + Real.log k := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  refine le_trans ?_ (le_add_of_nonneg_right (Real.log_nonneg h₁))
  rw [show 16*(d*strength v/T)*k = 16*strength v*(k*(1/T)*d) by ring]
  exact mul_le_of_le_one_right (by positivity) h

lemma large (hd : 0 < d) (hT : 0 < T) (hi : 0 < strength v) (hd' : d ≤ 1)
    (hm : 0 < m) (hc : 0 < c) (ht : (√T)^3 ≤ θ*d)
    (hθ : θ ≤ 1) (he : θ ≤ (strength v*(c/3*1/2/strength v))^2) :
    6 ≤ c*Pier.size m d T := by
  have hh := Tide.high hd hT hi hd' hm zero_lt_one (show 0 < c/3 by positivity) ht hθ he
  rw [show c*Pier.size m d T = 3*(c/3*(d/T)*target m 1 d) by unfold Pier.size target;ring]
  linarith

end Bulk.Dock
