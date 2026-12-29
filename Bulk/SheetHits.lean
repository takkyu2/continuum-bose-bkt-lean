module

public import Bulk.SheetPack
public import Bulk.ShiftAxis

/-! # Exact unit shifts in both lattice directions -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Finset Classical
open scoped ENNReal
open Planar Phase
open Bulk.RelayShift (Pairs Hits factor flipAvg pool avg)
variable {n b M u : ℕ} [NeZero n] {m : Mask n} {z : Plane}
open Bulk.Vector
open Bulk.RelayShift (Missing flip_flux)

def good (M : ℕ) (z : Plane) (m : Mask n) : Prop :=
  Hits M z m ∧ Hits M (flipPlane z) (m ∘ flipEdge n)

abbrev stepAt (n : ℕ) (z : Plane) (a : Fin 2) : Data n := (z a,0)

lemma pairs (h : good M z m) (a : Fin 2) :
    Pairs (entry (M:=M) z m) (stepAt n z a) := by
  intro A hA
  fin_cases a
  · have hh := h.1 A hA
    unfold Missing at hh
    push Not at hh
    obtain ⟨x,hx,y,hy,hd,hf⟩ := hh
    refine ⟨x,hx,y,hy,Prod.ext hf ?_⟩
    simp only [entry,stepAt,Prod.snd_add,add_zero,hd]
  · have hh := h.2 (A.map (flipCoins n M).toEmbedding) (by rwa [card_map])
    unfold Missing at hh
    push Not at hh
    obtain ⟨x,hx,y,hy,hd,hf⟩ := hh
    obtain ⟨x,hx',rfl⟩ := mem_map.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_map.mp hy
    simp only [Equiv.toEmbedding_apply,flip_flux] at hf
    have he : divergence (current m x) = divergence (current m y) := by
      funext v
      simpa only [Equiv.toEmbedding_apply,flip_div,Prod.swap_swap] using congrFun hd v.swap
    refine ⟨x,hx',y,hy',Prod.ext hf ?_⟩
    simp only [entry,stepAt,Prod.snd_add,add_zero,he]

theorem most_good :
    ∃ (M : ℕ) (p : ℝ) (n₀ : ℕ), 1 ≤ M ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
          ∀ z : Plane, μ.real {m | ¬good M z m} ≤ 1/32 := by
  obtain ⟨M,p,hM,hp,hp1,h⟩ := Bulk.RelayShift.most_hits
  obtain ⟨n₀,h⟩ := h (1/64) (by norm_num)
  refine ⟨M,p,n₀,hM,hp,hp1,fun n _ hn μ _ hμ z => ?_⟩
  let f : Mask n → Mask n := fun m => m ∘ flipEdge n
  have hf : Measurable f := measurable_of_finite _
  have h' : ErasureBound p (μ.map f) := by
    intro S
    unfold Measure.real
    rw [Measure.map_apply hf (.of_discrete)]
    have he : f ⁻¹' {m | ∀ e ∈ S, m e = true} =
        {m | ∀ e ∈ S.map (flipEdge n).toEmbedding, m e = true} := by
      ext m
      constructor
      · intro hm e he
        obtain ⟨a,ha,rfl⟩ := mem_map.mp he
        exact hm a ha
      · exact fun hm e he => hm _ (mem_map.mpr ⟨e,he,rfl⟩)
    rw [he]
    simpa only [Measure.real,card_map] using hμ (S.map (flipEdge n).toEmbedding)
  have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hv := h n hn _ h' (flipPlane z)
  unfold Measure.real at hv
  rw [Measure.map_apply hf (.of_discrete)] at hv
  change μ.real {m | ¬Hits M (flipPlane z) (f m)} < _ at hv
  have he : {m : Mask n | ¬good M z m} =
      {m | ¬Hits M z m} ∪ {m | ¬Hits M (flipPlane z) (f m)} := by
    ext m
    simp only [good,f,Set.mem_union,Set.mem_setOf_eq]
    tauto
  rw [he]
  refine (measureReal_union_le _ _).trans ?_
  linarith [h n hn _ hμ z]

end BoseGas2D.Gas.Sheet
