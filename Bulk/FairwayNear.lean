module

public import Bulk.FairwayBudget
public import Bulk.CabinVacuum

/-! # Cost of being close to the initial point at a later return -/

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

def near (L s : ℝ) (X : Paths (k+1) j) (z : Space) := Lagoon.disk L s (X 0 0) z

lemma near_meas (L s : ℝ) : Measurable (Function.uncurry (near (k:=k) (j:=j) L s)) := by
  change Measurable (fun d : Paths (k+1) j × Space => Lagoon.disk L s (d.1 0 0) d.2)
  fun_prop

lemma near_le (L s : ℝ) (X : Paths (k+1) j) (z : Space) : near L s X z ≤ 1 := by
  unfold near Lagoon.disk;split <;> simp

lemma near_kernel (hL : 0 < L) (hh : 0 < h) (s : ℝ) (k j : ℕ) (x y : Space) :
    kernel (k:=k) (j:=j) L h (near L s) x y =
      hop L ((k+1:ℕ)*duration h j) x y * Lagoon.disk L s x y := by
  rw [kernel_eq,← Cabin.total (width k j),duration,
    ← Canal.mass hL hh x y (span k j)]
  simp only [near,Canal.first]
  have he := Cabin.first_value (j:=span k j) L h x y 0
    (fun a _ => Lagoon.disk L s a y) (show Measurable
      (fun d : Space × Space => Lagoon.disk L s d.1 y) by fun_prop)
  rw [he,Canal.bridge,Canal.bridge,lintegral_mul_const _ (by fun_prop)]
  simp only [mul_one]

def profile (H : ℝ) (k : ℕ) := min 1 (64*Cabin.units*H^3*vacuum (k+1))

lemma profile_pos (hH : 0 < H) (k : ℕ) : 0 < profile H k := by
  have := Cabin.units_pos
  have := vacuum_pos (k:=k+1) (by omega)
  unfold profile;positivity

lemma near_budget (hL : 0 < L) (hT : 0 < T) (hH : 0 < H)
    (hl : 2*√((k+1:ℕ)*(1/T)) < L) (j : ℕ) :
    budget (k:=k) (j:=j) L T (near L (H*√(1/T))) (ENNReal.ofReal (profile H k)) := by
  have hβ := one_div_pos.mpr hT
  have ht : 0 < ((k+1:ℕ):ℝ)*(1/T) := by positivity
  have h₀ : 0 < (1/T)/(j+1) := by positivity
  rw [profile,(show Monotone ENNReal.ofReal from fun _ _ => ENNReal.ofReal_le_ofReal).map_min,ENNReal.ofReal_one]
  refine Budget.min (basic hL hT (near_le _ _)) ?_
  let t := ((k+1:ℕ):ℝ)*(1/T)
  have he : ENNReal.ofReal (64*Cabin.units*H^3*vacuum (k+1)) =
      ENNReal.ofReal (Cabin.crest t) * ENNReal.ofReal (64*(H*√(1/T))^3) := by
    rw [← ENNReal.ofReal_mul (Cabin.crest_pos ht).le,Cabin.scaled hβ (Nat.succ_pos k)]
    have h : 0 < √(1/T) := by positivity
    congr 1;field_simp
  rw [he]
  refine (disk_budget hL (by positivity) _).mono fun x y => ?_
  rw [near_kernel hL h₀,Inshore.mesh_time hT j]
  exact mul_le_mul_left (Cabin.cap hl ht le_rfl _ _) _

end Bulk.Fairway
