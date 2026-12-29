module

public import Bulk.FairwaySample
public import Bulk.FairwaySeries

/-! # Return and displacement counts in the interacting gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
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


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

def returns (G : Model (Leg j)) (L s : ℝ) (k : ℕ) (π : Perm ι) (X : ι → Leg j) :=
  ∑ i ∈ range k, charge G (near (k:=i) L s) π X

def escapes (G : Model (Leg j)) (L s : ℝ) (π : Perm ι) (X : ι → Leg j) :=
  charge G (far (k:=0) L s) π X

lemma returns_meas (G : Model (Leg j)) (L s : ℝ) (k : ℕ) (π : Perm ι) :
    Measurable (returns G L s k π) :=
  measurable_fun_sum _ fun _ _ => charge_meas G (near_meas ..) π

lemma escapes_meas (G : Model (Leg j)) (L s : ℝ) (π : Perm ι) :
    Measurable (escapes G L s π) :=
  charge_meas G (far_meas ..) π

lemma returns_mean (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hH : 0 < H)
    (hn : k < n) (hz : Ratios v L T x n) (hl : 2*√(k*(1/T)) < L)
    (hs : ∑ i ∈ range k, profile H i * Real.exp (x*((i+1:ℕ):ℝ)) ≤ ε) :
    ∀ᶠ j in atTop, let G := Inshore.mesh hv hL hT j
      part G n (returns G L (H*√(1/T)) k) ≤ ENNReal.ofReal (4*ε*n) * Z G n := by
  have h₁ (i : ℕ) (hi : i ∈ range k) : ∀ᶠ j in atTop,
      let G := Inshore.mesh hv hL hT j
      part G n (charge G (near (k:=i) L (H*√(1/T)))) ≤
        ENNReal.ofReal (4*(profile H i*Real.exp (x*((i+1:ℕ):ℝ)))*n) * Z G n := by
    have hi' := Nat.succ_le_of_lt (mem_range.mp hi)
    have hh : 2*√((i+1:ℕ)*(1/T)) < L := by
      refine lt_of_le_of_lt ?_ hl
      gcongr
    filter_upwards [sampled hv hL hT (hi'.trans_lt hn) (profile_pos hH i) hz] with j hj
    exact hj _ (near_meas ..) (near_le _ _) (near_budget hL hT hH hh j)
  filter_upwards [(range k).finite_toSet.eventually_all.mpr h₁] with j hj
  intro G
  unfold returns
  rw [← part_sum G n (fun i => charge G (near (k:=i) L (H*√(1/T)))) (range k)
    (fun _ _ => charge_meas G (near_meas ..))]
  refine (sum_le_sum hj).trans ?_
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg]
  · rw [← sum_mul,← mul_sum]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by gcongr)) _
  intro i _
  have := profile_pos hH i
  positivity

lemma escapes_mean (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hA : 0 ≤ A)
    (hn : 1 < n) (hz : Ratios v L T x n) (ha : 4*(Canal.rate A*Real.exp x) ≤ ε) :
    ∀ᶠ j in atTop, let G := Inshore.mesh hv hL hT j
      part G n (escapes G L (A*√(1/T))) ≤ ENNReal.ofReal (ε*n) * Z G n := by
  filter_upwards [sampled hv hL hT (k:=0) hn (Canal.rate_pos A) hz] with j hj
  have hb := far_budget hL (h:=(1/T)/(j+1)) (by positivity) hA 0 j
  rw [Inshore.mesh_time hT j,zero_add,Nat.cast_one,one_mul] at hb
  intro G
  refine (hj _ (far_meas ..) (far_le _ _) hb).trans ?_
  simp only [zero_add,Nat.cast_one,mul_one]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))) _

end Bulk.Fairway
