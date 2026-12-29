module

public import Bulk.TwistJoint

/-! # Half of a stack contracts except on a set exponentially small in its height -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic
variable {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

def supported (e : ZMod n → Planar.Edge n → Edge n) (B : Set (Planar.Mask n)) (m : Mask n) :=
  n/2 ≤ (univ.filter fun i => m ∘ e i ∉ B).card

lemma sparse_stack (e : ZMod n → Planar.Edge n → Edge n)
    (he : Function.Injective (Function.uncurry e)) (B : Set (Planar.Mask n))
    (hn : 2 ≤ n) (hp : 0 < p) (hd : 0 < d) (hμ : ErasureBound p μ)
    (h : ∀ (ν : Measure (Planar.Mask n)) [IsProbabilityMeasure ν], Planar.ErasureBound p ν →
      ν.real B ≤ d) :
    μ.real {m | ¬supported e B m} ≤ (8*d)^(n/2) := by
  let F := univ.powersetCard (n/2) (α := ZMod n)
  have hs : {m | ¬supported e B m} ⊆ ⋃ U ∈ F, block e B U ∅ := by
    intro m hm
    let G := univ.filter fun i => m ∘ e i ∉ B
    have hx : ¬ n/2 ≤ G.card := hm
    have hc : n/2 ≤ Gᶜ.card := by
      rw [card_compl,ZMod.card]
      omega
    obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hc
    refine Set.mem_iUnion₂.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hu⟩,?_,by simp⟩
    intro i hi
    by_contra hb
    exact (mem_compl.mp (hU hi)) (mem_filter.mpr ⟨mem_univ _,hb⟩)
  refine le_trans (measureReal_mono hs (measure_ne_top _ _)) ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hU (U) (hu : U ∈ F) : μ.real (block e B U ∅) ≤ d^(n/2) := by
    have hh := sparse_joint e he B hp hd hμ h U ∅ (by simp)
    simpa [(mem_powersetCard.mp hu).2] using hh
  refine (sum_le_sum hU).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hf : F.card ≤ 2^n :=
    (card_le_card (show F ⊆ (univ : Finset (ZMod n)).powerset from
      fun U _ => mem_powerset.mpr (subset_univ _))).trans_eq (by rw [card_powerset,card_univ,ZMod.card])
  have ht : (2:ℕ)^n ≤ 8^(n/2) := by
    rw [show (8:ℕ) = 2^3 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast (hf.trans ht)

end Bulk.Vector
