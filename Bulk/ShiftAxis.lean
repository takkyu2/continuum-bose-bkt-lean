module

public import Bulk.ShiftShare
public import Bulk.TwistAxis

/-! # Lift an exact planar shift without altering any cubic divergence -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Bulk.Vector Bulk.Cubic Bulk.Layers
variable {n M : ℕ} [NeZero n] {z : Space} {m : Mask n}

abbrev Data (n : ℕ) := ℝ × (Vertex n → ℤ)

def entry (z : Space) (m : Mask n) (l : Layer n) (x : Planar.Coins n M) : Data n :=
  let cur := Planar.current (restrict m l) x
  (BoseGas2D.Gas.Phase.flux (slice z l) cur, extend l (Planar.divergence cur))

def stepAt (n : ℕ) (z : Space) (a : Fin 3) : Data n := (z a,0)

lemma flip_flux (u : Gas.Plane) (m : Planar.Mask n) (x : Planar.Coins n M) :
    BoseGas2D.Gas.Phase.flux (flipPlane u) (Planar.current (m ∘ flipEdge n) (flipCoins n M x)) =
      BoseGas2D.Gas.Phase.flux u (Planar.current m x) := by
  unfold BoseGas2D.Gas.Phase.flux
  conv_rhs => rw [← Equiv.sum_comp (flipEdge n)]
  exact sum_congr rfl fun ⟨_,d⟩ _ => by cases d <;> rfl

lemma plain_pairs {a : Fin 3} (i : ZMod n)
    (h : Hits M (slice z (layer a i)) (restrict m (layer a i)))
    (he : slice z (layer a i) 0 = z a) :
    Pairs (entry (M:=M) z m (layer a i)) (stepAt n z a) := by
  intro A hA
  have hh := h A hA
  unfold Missing at hh
  push Not at hh
  obtain ⟨x,hx,y,hy,hd,hf⟩ := hh
  refine ⟨x,hx,y,hy,?_⟩
  rw [he] at hf
  exact Prod.ext hf (by simp only [entry,stepAt,Prod.snd_add,add_zero,hd])

lemma axis_pairs (a : Fin 3) (i : ZMod n)
    (h : Hits M (pole z a) (m ∘ view a i)) :
    Pairs (entry (M:=M) z m (layer a i)) (stepAt n z a) := by
  fin_cases a
  · exact plain_pairs _ h rfl
  · let l := layer (n:=n) 1 i
    let u := slice z l
    let s := restrict m l
    have h' : Hits M (flipPlane u) (s ∘ flipEdge n) := h
    intro A hA
    have hh := h' (A.map (flipCoins n M).toEmbedding) (by rwa [card_map])
    unfold Missing at hh
    push Not at hh
    obtain ⟨x,hx,y,hy,hd,hf⟩ := hh
    obtain ⟨x,hx',rfl⟩ := mem_map.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_map.mp hy
    simp only [Equiv.toEmbedding_apply,flip_flux] at hf
    have he : Planar.divergence (Planar.current s x) = Planar.divergence (Planar.current s y) := by
      funext v
      simpa only [Equiv.toEmbedding_apply,flip_div,Prod.swap_swap] using congrFun hd v.swap
    refine ⟨x,hx',y,hy',Prod.ext hf ?_⟩
    change extend l (Planar.divergence (Planar.current s y)) =
      extend l (Planar.divergence (Planar.current s x)) + 0
    rw [he,add_zero]
  · exact plain_pairs _ h rfl

end Bulk.RelayShift
