module

public import Bulk.TwistPad

/-! # Multiplying planar obstruction bounds without assuming independent erasures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic
variable {I : Type} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

def block (e : I → Planar.Edge n → Edge n) (B : Set (Planar.Mask n)) (U : Finset I)
    (S : Finset (Edge n)) :=
  {m : Mask n | (∀ i ∈ U, (m ∘ e i) ∈ B) ∧ ∀ x ∈ S, m x = true}

theorem sparse_joint (e : I → Planar.Edge n → Edge n) (he : Function.Injective (Function.uncurry e))
    (B : Set (Planar.Mask n)) (hp : 0 < p) (hd : 0 < d) (hμ : ErasureBound p μ)
    (h : ∀ (ν : Measure (Planar.Mask n)) [IsProbabilityMeasure ν], Planar.ErasureBound p ν →
      ν.real B ≤ d) (U : Finset I) (S : Finset (Edge n))
    (hf : ∀ i ∈ U, ∀ x, e i x ∉ S) :
    μ.real (block e B U S) ≤ d^U.card * p^S.card := by
  induction U using Finset.induction_on generalizing S with
  | empty => simpa [block] using hμ S
  | @insert i U hi ih =>
    let f := fun m : Mask n => m ∘ e i
    let ν := (μ.restrict (block e B U S)).map f
    have hm : Measurable f := Measurable.of_discrete
    have hu (R : Set (Planar.Mask n)) :
        ν.real R = μ.real (f ⁻¹' R ∩ block e B U S) := by
      unfold ν
      rw [Measure.real,Measure.real,
        Measure.map_apply hm (Set.toFinite _).measurableSet,
        Measure.restrict_apply (Set.toFinite _).measurableSet]
    have hu0 : ν.real Set.univ ≤ d^U.card * p^S.card := by
      rw [hu,Set.preimage_univ,Set.univ_inter]
      exact ih S (fun l hl => hf l (mem_insert_of_mem hl))
    have hν (R : Finset (Planar.Edge n)) : ν.real (erased R) ≤ d^U.card * p^S.card * p^R.card := by
      have h1 : ∀ l ∈ U, ∀ x, e l x ∉ S ∪ R.image (e i) := by
        intro l hl x hx
        rcases mem_union.mp hx with hb|hb
        · exact hf l (mem_insert_of_mem hl) x hb
        obtain ⟨y,_,hy⟩ := mem_image.mp hb
        obtain rfl := congrArg Prod.fst (he (a₁ := (i,y)) (a₂ := (l,x)) hy)
        contradiction
      have h2 : Disjoint S (R.image (e i)) := by
        refine disjoint_left.mpr fun t hs ht => ?_
        obtain ⟨y,_,rfl⟩ := mem_image.mp ht
        exact hf i (mem_insert_self _ _) y hs
      have h3 : Function.Injective (e i) :=
        fun x y hxy => congrArg Prod.snd (he (a₁ := (i,x)) (a₂ := (i,y)) hxy)
      have hh := ih _ h1
      rw [card_union_of_disjoint h2,card_image_of_injective _ h3,pow_add,← mul_assoc] at hh
      rw [hu]
      refine le_trans (measureReal_mono ?_) hh
      rintro m ⟨hr,hU,hs⟩
      refine ⟨hU,fun x hx => ?_⟩
      rcases mem_union.mp hx with h'|h'
      · exact hs x h'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
      exact hr y hy
    have hw := padded_le (by positivity) hu0 hν B h
    rw [hu] at hw
    rw [card_insert_of_notMem hi,pow_succ,mul_right_comm]
    refine le_trans (measureReal_mono ?_) hw
    rintro m ⟨h1,h2⟩
    exact ⟨h1 i (mem_insert_self _ _),fun l hl => h1 l (mem_insert_of_mem hl),h2⟩

end Bulk.Vector
