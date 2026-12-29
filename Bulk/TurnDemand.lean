module

public import Bulk.TurnClaim
public import Bulk.TurnSmall

/-! # The exchange estimate for every fixed set of spectator paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


structure Demand (X : Par) (b m k : ℕ) (p : ℝ) : Prop where
  cal : Calibrated b m
  fits : b^k ≤ X.N
  pos : 0 < p
  trials : Tail m (4*X.M₁) (rate X) p

variable [NeZero X.N] {b m k : ℕ} {p : ℝ}

lemma flagged_table {N M : ℕ} [NeZero n] {D : Table (Fin n)} {r : ℝ}
    (hy : D.Bounded r) (hc : Calibrated b m) (hp : 0 < p) (ht : Tail m M r p)
    (V : Perm (Fin n) → Finset (Vertex N))
    (hs : ∀ π, ∀ z ∈ region b k, embed N z ∉ V π → D.Supply M π z) :
    Claim b m k p (fun π U => if U ⊆ V π then D.total π else 0) := by
  let F := fun (π : Perm (Fin n)) z => embed N z ∈ V π
  have he (U : Finset Point) (π : Perm (Fin n)) :
      U.image (embed N) ⊆ V π ↔ ∀ z ∈ U, F π z := Finset.image_subset_iff
  unfold Claim
  simp only [Finset.empty_subset,ite_true]
  refine le_trans (hy.bound (j := k) hc F hp.le ht (fun π _ => hs π)) ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun U _ => mul_le_mul_right
    (Finset.sum_le_sum fun π _ => ?_) _)
  by_cases hz : ∀ z ∈ U, F π z
  · rw [ite_eq_left hz, ite_eq_left ((he U π).mpr hz)]
  · rw [ite_eq_right hz]
    exact zero_le

lemma Demand.table [NeZero n] (hd : Demand X b m k p) (h : Good X H j) (hl : X.r₀ = -1) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B y : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (ω : Inner (Fin n) j) :
    Claim b m k p (fun π V => if V ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω then
      (matrix h hU σ S₁ S₂ A B y ω).total π else 0) := by
  exact flagged_table (D := matrix h hU σ S₁ S₂ A B y ω) (matrix_bound h hU)
    hd.cal hd.pos (by simpa [rate,hl] using hd.trials) (fun π => flag X G (S₁ ∪ S₂) A (B ∘ π) y ω)
    (fun π z hz hn => matrix_supply (B := B) (y := y) (ω := ω) (S₁ := S₁) (S₂ := S₂)
      (σ := σ) h hU hv ha hd.fits π z hz hn)

lemma Demand.shielded [NeZero n] (hd : Demand X b m k p) (h : Good X H j) (hr : Room X H) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (ha : ∀ i, A i ∈ cell X.L)
    (B y : Fin n → Space) (σ S₁ S₂ : Finset (Fin n)) (ω : Inner (Fin n) j) :
    Claim b m k p (fun π V => if V ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω then
      (gas h hU σ S₁ S₂ A B y ω).total π else 0) := by
  let F := fun (π : Perm (Fin n)) z => embed X.N z ∈ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω
  have he (U : Finset Point) (π : Perm (Fin n)) :
      U.image (embed X.N) ⊆ flag X G (S₁ ∪ S₂) A (B ∘ π) y ω ↔ ∀ z ∈ U, F π z :=
    Finset.image_subset_iff
  have ht := hd.trials
  rw [rate,if_neg (show X.r₀ ≠ -1 by linarith [hr.positive])] at ht
  have hs := gas_small (σ := σ) (S₁ := S₁) (S₂ := S₂) (A := A) (B := B) (y := y)
    (ω := ω) h hU hr
  unfold Claim
  simp only [Finset.empty_subset,ite_true]
  refine le_trans (hs.bound (j := k) hd.cal F hd.pos.le ht
    (fun π z hz hn => matrix_supply h hU hv ha hd.fits π z hz hn)) ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun U _ => mul_le_mul_right
    (Finset.sum_le_sum fun π _ => ?_) _)
  by_cases hz : ∀ z ∈ U, F π z
  · rw [ite_eq_left hz, ite_eq_left ((he U π).mpr hz)]
  · rw [ite_eq_right hz]
    exact zero_le

end Bulk.Turn
