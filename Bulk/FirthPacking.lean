module

public import Bulk.FirthTail
public import Bulk.ReturnsBound
public import Bulk.TideBound

/-! # Keeping long labels after removing near neighbors -/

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

open Tide (miss target trace)
open Fen (shortage)


lemma packed (hO : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R)
    (hc : 0 ≤ c) (π : Perm (Fin n)) (P : Vec Space n) :
    miss L R b (x/2) O q π P ≤ fac (-(c*(x/2))) * fac (c*shortage L R b O n P) +
      loss L R x O q π P := by
  unfold miss
  split
  · exact zero_le
  rename_i hn
  rw [loss,flag]
  split
  · exact le_add_left le_rfl
  rename_i h
  refine le_add_right ?_
  rw [fac_mul,← fac_zero,fac_le]
  have hs : x/2 ≤ shortage L R b O n P := by
    by_contra! hf
    apply hn
    apply Tide.retain hO hR hb
    unfold initial at h
    unfold shortage at hf
    simp_rw [Fen.pop_sum] at hf
    simp_rw [Tide.zone_at] at h
    linarith
  linarith only [mul_le_mul_of_nonneg_left hs hc]

lemma packing (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hO : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R)
    (hc : 0 ≤ c) (hp : Reed.moment v L T c (shortage L R b O) n ≤
      fac (c*(x/4))*Surf.Z v L T n) (q : ℕ) :
    trace hv hL hT (miss (n:=n) L R b (x/2) O q) ≤ fac (-(c*(x/4)))*Surf.Z v L T n +
      trace hv hL hT (loss (n:=n) L R x O q) := by
  have hw : Measurable (shortage L R b O n) :=
    (Fen.pop_meas _ _ _ _).sub (measurable_fun_sum _ (fun _ _ => Rush.rank_meas _ _ _ _ _))
  have hh : Measurable (fun P : Vec Space n => fac (c*shortage L R b O n P)) :=
    fac_meas.comp (measurable_const.mul hw)
  rw [Fen.moment_eq'] at hp
  refine (Tide.pay hv hL hT hh (packed hO hR hb hc)).trans
    (add_le_add ((mul_le_mul_right hp _).trans_eq ?_) le_rfl)
  rw [← mul_assoc,fac_mul,show -(c*(x/2))+c*(x/4) = -(c*(x/4)) by ring]

lemma absorb (hD : 0 ≤ D) (hs : 3+7*D ≤ s)
    (h : U ≤ fac (-(2*s))*V + (2+7*ENNReal.ofReal D)*(fac (-(2*s))*V)) :
    U ≤ fac (-s)*V := by
  have hh : 1+(2+7*ENNReal.ofReal D) ≤ fac s := by
    have he : 3+7*D ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have hm := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at hm
    unfold fac
    refine le_trans ?_ hm
    exact le_of_eq (by ring)
  refine h.trans ?_
  calc
    _ = (1+(2+7*ENNReal.ofReal D))*(fac (-(2*s))*V) := by ring
    _ ≤ fac s * (fac (-(2*s))*V) := mul_le_mul_left hh _
    _ = _ := by rw [← mul_assoc,fac_mul,show s + -(2*s) = -s by ring]

end Bulk.Firth
