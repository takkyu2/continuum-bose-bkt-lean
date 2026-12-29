module

public import Bulk.TallyTable
public import Bulk.BeaconMoment
public import Bulk.WalkBand

/-! # Independently marked pairs in the original physical permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Counted
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Tally
open BoseGas2D.Gas (orbit)
variable {x₀ y₀ U₀ w₀ : ℝ}


lemma moment (h : UnitLaw (markWeight α (ι:=Fin n))) (π : Perm (Fin n)) :
    (avg (markWeight α) (fun W => score W π))^2 ≤ n*α + α^2 * pairs univ π := by
  refine (h.sq (fun W => score W π)).trans (le_trans (b:=avg (markWeight α)
    (fun W => pairs W π)) (h.mono fun W => ?_) (Turn.Beacon.collision_expect h π))
  exact (pow_le_pow_left₀ (score_nn W π) (min_le_left ..) 2).trans
    (Real.sq_sqrt (pairs_nn W π)).le

lemma loss (π : Perm (Fin n)) (x : ℝ) (hx : 0 ≤ x) :
    pairs univ π ≤ n*(x+labels x π) := by
  have h₁ : longest π ≤ x + labels x π := by
    cases n with
    | zero =>
      have he := long_le π
      simp at he
      exact he.trans (add_nonneg hx (labels_nn ..))
    | succ n => exact Turn.tag_det π hx
  calc
    pairs univ π ≤ ∑ _i : Fin n, longest π := by
      refine sum_le_sum fun i _ => ?_
      rw [count_univ]
      exact long_ge π i
    _ = n * longest π := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

end Bulk.Counted
