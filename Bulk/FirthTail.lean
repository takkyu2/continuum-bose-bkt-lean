module

public import Bulk.FirthPass

/-! # One exponential rate for all sources of insufficient initial occupation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Firth
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}

open Classical Unfold
open BoseGas2D.Gas.LoopBounds (blockNext)
open Quay (sample many mobile)
open Cape (visits region tiltAt)
open Cove (Vec)
open Porch (rotate population slice)
open Channel (Scale dilute twice)
open Cane (Separated)
open Tide (zone)
open Shoal (Inside)
open Basin (fac)
open Pier (size)
open Metric (ball)
open Deck (flag)
variable {ρ γ σ a₁ x₀ c₁ c₂ J : ℝ} {P : Scale ρ} {u₁ : Fin (j+1)}
    {F G : Perm (Fin n) → Paths n j → ℝ≥0∞} {p₀ : Vec Space n}


lemma tail (hv : IsRepulsive v) (hL : 0 < L) (P : Scale ρ) (hi : 0 < strength v)
    (hA : 0 < A) (hO : Separated L (A/√P.d) O) (hq : 1 ≤ q)
    (hD : 0 ≤ D) (hx : 0 < x) (hx' : x ≤ 1) (hα : 0 < α) (hi' : α ≤ strength v)
    (hb : 6*x ≤ 1/(16*B)) (he : 2*C*A^3+1 ≤ D*x)
    (hs : 1 ≤ (P.d*strength v/P.T)*(x*(m/√P.d)))
    (hu : ∀ᶠ j : ℕ in atTop,
      sample hv hL P.T n (twice j) (tiltAt q (α*P.ratio) (visits L (A/√P.d) O)) ≤
      fac (-(α/(16*B)*size m P.d P.T))*Surf.Z v L P.T n)
    (hv' : ∀ᶠ j : ℕ in atTop,
      sample hv hL P.T n j (many L (A/√P.d) (A/√P.d) O 0 (x*(m/√P.d))) ≤
      7*(fac (-(x*strength v/8*size m P.d P.T))*Surf.Z v L P.T n))
    (hw : Current.laplace v L P.T (2*(P.d*strength v/P.T)) (Cane.field L (A/√P.d) O) n ≤
      fac (2*(P.d*strength v/P.T)*(C*(m*(P.d*(A/√P.d)^3)))) * Surf.Z v L P.T n) :
    Tide.trace hv hL P.hot (loss (n:=n) L (A/√P.d) (x*(m/√P.d)) O q) ≤
      (2+7*ENNReal.ofReal D)*(fac (-(x*α/8*size m P.d P.T))*Surf.Z v L P.T n) := by
  have hd := P.pos
  have ht := P.hot
  have hr := P.ratio_pos
  have hx₀ : 0 < x*(m/√P.d) :=
    pos_of_mul_pos_right (one_pos.trans_le hs) (by positivity)
  have hs' : 0 ≤ size m P.d P.T := by unfold size;positivity
  have hc := pass hv hL P.hot hO (by positivity) hq hD (by positivity) hx₀ hs
    (by positivity) hu hv'
  have hz := hc.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hw _)))
  rw [← mul_assoc (fac (α*P.ratio*(3*(x*(m/√P.d))))),fac_mul] at hz
  refine combine hz ?_ ?_ ?_
  · rw [show α*P.ratio*(3*(x*(m/√P.d))) = 3*x*α*size m P.d P.T by
      unfold Channel.Scale.ratio Channel.Scale.time size;ring,← neg_mul,← add_mul,← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs'
    rw [show α/(16*B)=α*(1/(16*B)) by ring]
    linarith only [mul_le_mul_of_nonneg_left hb hα.le,mul_pos hx hα]
  · exact neg_le_neg (mul_le_mul_of_nonneg_right (by gcongr) hs')
  rw [(units (D:=D) (x:=x) (I:=strength v) (C:=C) hd A P.T m).1,
    (units (D:=D) (x:=x) (I:=strength v) (C:=C) hd A P.T m).2,← neg_mul,← add_mul,← neg_mul _ (size m P.d P.T)]
  refine mul_le_mul_of_nonneg_right ?_ hs'
  linarith only [mul_le_mul_of_nonneg_left he hi.le,hi',hi,mul_le_of_le_one_left hα.le hx']

end Bulk.Firth
