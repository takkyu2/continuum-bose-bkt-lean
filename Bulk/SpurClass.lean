module

public import Bulk.SpurOpen

/-! # Reassembling the fibers without counting any open permutation twice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spur
open Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}
variable {x y : Vertex k} {s : ℝ}


omit [NeZero k]

def key (c : ι → Paint) (σ : Perm ι) : {i // c i = none} → ι := fun i => σ i

lemma same_key : key c σ = key c π ↔ Same c π σ :=
  ⟨fun h i hi => congrFun h.symm ⟨i,hi⟩,fun h => funext fun i => (h i i.property).symm⟩

lemma wins_same (he : Same c π σ) : wins D π c a x y = wins D σ c a x y := by
  have hh : opened D π c a x y = opened D σ c a x y := by
    unfold opened
    simp only [← same_key,same_key.mpr he]
  rw [wins,wins,hh,same_fiber he]

lemma paid_class (h : Bounded D r) (c : ι → Paint) (a : ι → Bool)
    (f : Perm ι → ι → ℝ≥0∞)
    (hf : ∀ τ σ i, Allow D τ c a → Same c τ σ → Break D c a x y σ i →
      mass D r τ c a ≤ f σ i) (π : Perm ι) :
    (∑ σ with key c σ = key c π, mass D r σ c a * ENNReal.ofReal (wins D σ c a x y)) ≤
      ∑ σ with key c σ = key c π, ∑ i, f σ i := by
  let U := univ.filter fun σ => key c σ = key c π
  let V := fiber D π c a
  have hv : V ⊆ U := fun σ hs => mem_filter.mpr ⟨mem_univ _,
    same_key.mpr (in_fiber.mp hs).1⟩
  rw [← sum_subset hv (f:=fun σ => mass D r σ c a * ENNReal.ofReal (wins D σ c a x y)) (by
    intro σ hs he
    rw [show mass D r σ c a = 0 from Classical.byContradiction fun hu =>
      he (in_fiber.mpr ⟨same_key.mp (mem_filter.mp hs).2,allowed hu⟩),zero_mul])]
  by_cases hv' : V.Nonempty
  · obtain ⟨τ,hτ⟩ := hv'
    obtain ⟨ht,ht'⟩ := in_fiber.mp hτ
    have he : ∀ σ ∈ V, mass D r σ c a * ENNReal.ofReal (wins D σ c a x y) =
        mass D r τ c a * ENNReal.ofReal (wins D π c a x y) := by
      intro σ hs
      obtain ⟨hs₁,hs₂⟩ := in_fiber.mp hs
      rw [← wins_same hs₁,h.equal_mass hs₂ ht' (fun i hi => (hs₁ i hi).symm.trans (ht i hi))]
    rw [sum_congr rfl he,wins]
    by_cases ho : V.card ≤ (opened D π c a x y).card
    · rw [mark_true ho,ENNReal.ofReal_one,mul_one,sum_const,nsmul_eq_mul]
      refine le_trans (mul_le_mul_left (Nat.cast_le.mpr ho) _) ?_
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans ?_ (show (∑ p ∈ U ×ˢ (univ : Finset ι), f p.1 p.2) ≤ _ from
        le_of_eq (sum_product ..))
      refine le_trans (sum_le_sum (g:=fun p => f p.1 p.2) ?_) (sum_le_sum_of_subset ?_)
      · intro p hp
        obtain ⟨h₁,h₂⟩ := (mem_filter.mp hp).2
        exact hf _ _ _ ht' (fun i hi => (ht i hi).symm.trans (h₁ i hi)) h₂
      intro p hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        same_key.mpr (mem_filter.mp hp).2.1⟩,mem_univ _⟩
    rw [mark_false ho]
    simp
  rw [not_nonempty_iff_eq_empty.mp hv',sum_empty]
  exact zero_le

lemma paid_all (h : Bounded D r) (c : ι → Paint) (a : ι → Bool)
    (f : Perm ι → ι → ℝ≥0∞)
    (hf : ∀ τ σ i, Allow D τ c a → Same c τ σ → Break D c a x y σ i →
      mass D r τ c a ≤ f σ i) :
    (∑ σ, mass D r σ c a * ENNReal.ofReal (wins D σ c a x y)) ≤
      ∑ σ, ∑ i, f σ i := by
  have hu : ∀ σ ∈ (univ : Finset (Perm ι)), key c σ ∈ univ.image (key c) :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hu,← sum_fiberwise_of_maps_to hu (fun σ => ∑ i, f σ i)]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨π,_,rfl⟩ := mem_image.mp hz
  exact paid_class h c a f hf π

end Bulk.Spur
