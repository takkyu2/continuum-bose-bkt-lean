module

public import Bulk.LockRows

/-! # Consecutive step factors and intra-slice potential on the grouped paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lock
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
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

def after (π : Perm (Fin n)) (P : Table n k) (u : Fin (k+1)) : Vec Space n :=
  fun i => blockNext (value P i) (value P (π i)) u

@[fun_prop] lemma after_meas (π : Perm (Fin n)) (u : Fin (k+1)) :
    Measurable (fun P => after π P u) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold after blockNext value
  split <;> fun_prop

def chunk (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) (W : Row n k j) :=
  ∏ u, Harbor.gas v L h l (W u) (after π (read W) u)

lemma chunk_meas (hv : Measurable v) (L h : ℝ) (l : ℕ) (π : Perm (Fin n)) :
    Measurable (chunk (k:=k) (j:=j) v L h l π) :=
  Finset.measurable_prod _ fun u _ => gas_comp hv L h l (measurable_pi_apply u)
    ((after_meas π u).comp (read_meas n k j))

lemma step (ha : a+1 = (k+1)*(j+1)) (Y : Paths n a) (π : Perm (Fin n))
    (u : Fin (k+1)) (i : Fin n) :
    after π (read (divide ha Y)) u i =
      blockNext (blocks ha (Y i)) (fun _ _ => Y (π i) 0) u 0 := by
  unfold after value read Harbor.head divide blockNext
  split
  · rfl
  exact Canal.first ha _

lemma links_eq (ha : a+1 = (k+1)*(j+1)) (Y : Paths n a) (π : Perm (Fin n))
    (L h : ℝ) : links (blockKernel (hop L h)) π Y =
    ∏ u, Harbor.product L h (divide ha Y u) (after π (read (divide ha Y)) u) := by
  unfold Harbor.product links
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [blockKernel_eq_arc,← arc_blocks ha,chain,blockKernel]
  refine prod_congr rfl fun u _ => ?_
  rw [blockKernel_eq_arc,step]
  rfl

lemma damp_eq (ha : a+1 = (k+1)*(j+1)) (Y : Paths n a) (v : Space → ℝ≥0∞)
    (L h : ℝ) (l : ℕ) :
    fac (-pairSum (legEnergy v L h l) Y) =
      ∏ u, fac (-pairSum (legEnergy v L h l) (divide ha Y u)) := by
  simp only [pairSum_legEnergy,fac]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum,
    sum_neg_distrib,← Finset.mul_sum]
  let e := (finProdFinEquiv (m:=k+1) (n:=j+1)).trans (finCongr ha.symm)
  rw [← Fintype.sum_prod_type',← Equiv.sum_comp e]
  rfl

lemma chunk_eq (ha : a+1 = (k+1)*(j+1)) (Y : Paths n a) (π : Perm (Fin n))
    (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) :
    Harbor.full v L h l π Y = chunk v L h l π (divide ha Y) := by
  unfold Harbor.full Shore.dens chunk Harbor.gas
  rw [prod_mul_distrib,links_eq ha,← damp_eq]
  rfl

end Bulk.Lock
