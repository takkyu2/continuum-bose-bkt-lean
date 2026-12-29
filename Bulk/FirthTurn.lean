module

public import Bulk.CapeBound
public import Bulk.QuayBound
public import Bulk.PorchBound

/-! # Observing the path at an arbitrary phase of a period -/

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


def roll (π : Perm (Fin n)) (Y : Paths n j) (t : ℕ) := (rotate π)^[t] Y

lemma expose_at (π : Perm (Fin n)) (Y : Paths n j) (i : Fin n)
    (u : Fin (j+1)) (r : ℕ) (hr : u.val + r < j+1) :
    roll π Y r i u = Y i ⟨u.val+r,hr⟩ := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [roll,Function.iterate_succ_apply',Porch.shift,blockNext,dite_eq_left (by omega)]
    exact (ih ⟨u.val+1,by omega⟩ (by simp;omega)).trans
      (congrArg (Y i) (Fin.ext (by simp;omega)))

lemma exposed (π : Perm (Fin n)) (Y : Paths n j) (i : Fin n) (u : Fin (j+1)) :
    roll π Y u.val i 0 = Y i u :=
  (expose_at π Y i 0 _ (by simp;omega)).trans (congrArg (Y i) (Fin.ext (by simp)))

lemma endpoint (π : Perm (Fin n)) (Y : Paths n j) (i : Fin n)
    (u : Fin (j+1)) (r : ℕ) (hr : u.val+r = j+1) :
    roll π Y r i u = Y (π i) 0 := by
  induction r generalizing u with
  | zero => omega
  | succ r ih =>
    rw [roll,Function.iterate_succ_apply',Porch.shift,blockNext]
    split
    · exact ih _ (by simp;omega)
    have : r = 0 := by omega
    subst r; rfl

lemma shift_meas (π : Perm (Fin n)) (r : ℕ) :
    Measurable (fun Y : Paths n j => roll π Y r) := by
  have h : Measurable (rotate π (j:=j)) := by
    unfold rotate
    fun_prop
  exact h.iterate r

lemma invariant (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ)
    (hf : ∀ π, Measurable (F π)) (r : ℕ) :
    sample hv hL T n j (fun π Y => F π (roll π Y r)) = sample hv hL T n j F := by
  let H := Harbor.full v L ((1/T)/(j+1)) (Kernel.cutoff hv hL) (n:=n) (j:=j)
  have hm (π : Perm (Fin n)) : Measurable (H π) := Harbor.full_meas hv.measurable _ _ _ _ _
  have h (π : Perm (Fin n)) :
      (∫⁻ Y, F π (roll π Y r) * H π Y ∂Measure.pi fun _ => cellLegs L j) =
      ∫⁻ Y, F π Y * H π Y ∂Measure.pi fun _ => cellLegs L j := by
    induction r with
    | zero => rfl
    | succ r ih =>
      refine Eq.trans ?_ ih
      conv_rhs => rw [← Porch.preserve L π]
      refine lintegral_congr fun Y => ?_
      unfold H
      rw [Porch.weights]
      rfl
  unfold sample Anchor.grid
  erw [lintegral_finsetSum _ (fun π _ => ((hf π).comp (shift_meas π r)).mul (hm π)),
    lintegral_finsetSum _ (fun π _ => (hf π).mul (hm π))]
  exact congrArg (_ * ·) (sum_congr rfl fun π _ => h π)

end Bulk.Firth
