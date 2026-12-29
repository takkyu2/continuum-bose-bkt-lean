module

public import Bulk.BraidPayment
public import Bulk.BraidToll
public import Bulk.TurnBound

/-! # A complete block and a relative budget for losses of midpoint mass -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}
    {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j}


structure Setting where
  b : ℕ
  m : ℕ
  k : ℕ
  p : ℝ
  ε : ℝ
  η : ℝ
  B : ℝ

structure Fits (X : Par) (R : Setting) (H : ℝ) (j : ℕ) : Prop where
  good : Good X H j
  room : Room X H
  complete : R.b^R.k = X.N
  refined : Net.Refined R.b R.m R.ε
  price : 0 < R.p
  trials : Tail R.m (4*X.M₁) (fraction X / 8) R.p
  nn : 0 ≤ R.η
  le : R.η ≤ 1
  budget : X.K * loss H X.r₀ ≤ R.η * (32 * (fraction X / 8))
  mass : 0 ≤ R.B

variable {R : Setting}

lemma region_eq (h : b^k = N) :
    region b k = Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N) := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simpa only [Finset.mem_product,Finset.mem_range] using embed_bounds h.le hz
  · rw [region,descend_card,Finset.card_product,Finset.card_product,Finset.card_range,
      ← h,← pow_mul,Nat.mul_comm,pow_mul]
    exact le_of_eq (by ring)

lemma home_mem (h : b^k = N) {s : ℝ} (hs : 0 < s) {x : Space} (hx : x ∈ cell (N*s)) :
    home s x ∈ region b k := by
  rw [region_eq h]
  simp only [Finset.mem_product,Finset.mem_range,home]
  exact ⟨(sq_bounds hs hx 0).2,(sq_bounds hs hx 1).2,(sq_bounds hs hx 2).2⟩

lemma outside (h : Good X H j)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    {π : Perm (Fin n)} (he : (matrix h hU σ S₁ S₂ A B y ω).back π ≠ 0) :
    OutsideOK X σ G A (B ∘ π) y ω := by
  change weight X U σ G S₁ S₂ A (B ∘ π) y ω ≠ 0 at he
  unfold weight at he
  split at he
  · rename_i ht; exact ht.1
  · exact absurd rfl he

lemma Fits.covered [NeZero X.N] (h : Fits X R H j) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (ha : ∀ i, A i ∈ cell X.L) :
    Table.Covered (matrix h.good hU σ S₁ S₂ A B y ω) σ R.b R.k X.K := by
  refine ⟨fun i => home_mem h.complete h.good.side (ha i),?_,?_⟩
  · intro π he i hi
    exact (outside h.good hU he).1 (Finset.mem_sdiff.mp hi.1).1
  intro π he z _
  have ht := outside h.good hU he
  apply Nat.cast_le.mpr
  let I := Finset.univ.filter fun i =>
    (matrix h.good hU σ S₁ S₂ A B y ω).startOK i ∧ home X.s (A i) = z
  rcases I.eq_empty_or_nonempty with hh|⟨i,hi⟩
  · change I.card ≤ _
    rw [hh,Finset.card_empty]; exact Nat.zero_le _
  have h1 := (Finset.mem_filter.mp hi).2
  have hg := (Finset.mem_sdiff.mp h1.1.1).1
  refine le_trans (Finset.card_le_card ?_) (ht.2.1 i hg).1.1
  intro t ht'
  have h2 := (Finset.mem_filter.mp (show t ∈ I from ht')).2
  refine Finset.mem_filter.mpr ⟨ht.1 (Finset.mem_sdiff.mp h2.1.1).1,?_⟩
  have hx : boxOf X.L X.N (A i) = boxOf X.L X.N (A t) := by
    rw [Par.L,← squareOf_eq (NeZero.pos _) h.good.side,← squareOf_eq (NeZero.pos _) h.good.side,
      ← home_sq h.good.side (ha i),← home_sq h.good.side (ha t),h1.2,h2.2]
  exact (near_of_boxOf (NeZero.pos _) h.good.side hx).trans (by linarith [h.good.side])

end Bulk.Turn.Beacon
