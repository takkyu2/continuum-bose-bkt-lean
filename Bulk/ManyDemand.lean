module

public import Bulk.ManyShield
public import Bulk.ManyClaim
public import Bulk.TurnDemand

/-! # Rank statistics — Providing the flag estimate to the two exchange integrals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}

structure Precise (zRank : ℕ) (X : Par) (b m k : ℕ) (p : ℝ) : Prop extends Demand X b m (height k) p where
  ready : ProgramR zRank b m k
  sound : Sound b k p

variable [NeZero X.N] {b m k : ℕ} {p : ℝ}

lemma full_table {N M : ℕ} [NeZero n] {D : Table (Fin n)} {r : ℝ}
    (hy : D.Bounded r) (hh : ProgramR zRank b m k) (hc : Sound b k p) (ht : Tail m M r p)
    (V : Perm (Fin n) → Finset (Vertex N))
    (hs : ∀ π, ∀ z ∈ region b (height k), embed N z ∉ V π → D.Supply M π z) :
    Ruling zRank b m k p (fun π U => if U ⊆ V π then D.total π else 0) := by
  let F := fun (π : Perm (Fin n)) z => embed N z ∈ V π
  have he (U : Finset Point) (π : Perm (Fin n)) :
      U.image (embed N) ⊆ V π ↔ ∀ z ∈ U, F π z := Finset.image_subset_iff
  unfold Ruling
  simp only [Finset.empty_subset,ite_true]
  refine le_trans (match_bound hy hh hc F ht (fun π _ => hs π)) ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun U _ => mul_le_mul_right
    (Finset.sum_le_sum fun π _ => ?_) _)
  by_cases hz : ∀ z ∈ U, F π z
  · rw [ite_eq_left hz, ite_eq_left ((he U π).mpr hz)]
  · rw [ite_eq_right hz]
    exact zero_le

lemma Precise.table [NeZero n] (hd : Precise zRank X b m k p) (h : Good X H j) (hl : X.r₀ = -1) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B y : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (ω : Inner (Fin n) j) :
    Ruling zRank b m k p (fun π V => if V ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω then
      (matrix h hU σ S₁ S₂ A B y ω).total π else 0) := by
  exact full_table (D := matrix h hU σ S₁ S₂ A B y ω) (matrix_bound h hU)
    hd.ready hd.sound (by simpa [Turn.rate,hl] using hd.trials) (fun π => flag X G (S₁ ∪ S₂) A (B ∘ π) y ω)
    (fun π z hz hn => matrix_supply (B := B) (y := y) (ω := ω) (S₁ := S₁) (S₂ := S₂)
      (σ := σ) h hU hv ha hd.fits π z hz hn)

lemma Precise.shielded [NeZero n] (hd : Precise zRank X b m k p) (h : Good X H j) (hr : Room X H) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B y : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (ω : Inner (Fin n) j) :
    Ruling zRank b m k p (fun π V => if V ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω then
      (gas h hU σ S₁ S₂ A B y ω).total π else 0) := by
  let F := fun (π : Perm (Fin n)) z => embed X.N z ∈ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω
  have he (U : Finset Point) (π : Perm (Fin n)) :
      U.image (embed X.N) ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω ↔ ∀ z ∈ U, F π z :=
    Finset.image_subset_iff
  have ht := hd.trials
  rw [Turn.rate,ite_eq_right (show X.r₀ ≠ -1 by linarith [hr.positive])] at ht
  have hs := gas_small (σ := σ) (S₁ := S₁) (S₂ := S₂) (A := A) (B := B) (y := y)
    (ω := ω) h hU hr
  unfold Ruling
  simp only [Finset.empty_subset,ite_true]
  refine le_trans (shadow hs hd.ready hd.sound F ht
    (fun π z hz hn => matrix_supply h hU hv ha hd.fits π z hz hn)) ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun U _ => mul_le_mul_right
    (Finset.sum_le_sum fun π _ => ?_) _)
  by_cases hz : ∀ z ∈ U, F π z
  · rw [ite_eq_left hz, ite_eq_left ((he U π).mpr hz)]
  · rw [ite_eq_right hz]
    exact zero_le

end Bulk.Many
