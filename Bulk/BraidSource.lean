module

public import Bulk.BraidTag

/-! # Keep the sources of all tagged outputs in the realization of a routing law -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Braid
open Bulk.Block Bulk.Wire Classical Sum Bulk.Net Bulk.Net.Mosaic
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}
    {X : ι → Point} {c : ι → Paint} {d : Way} {u : ι → ι → ℝ} {K B ε : ℝ}


lemma sourced [Nonempty ι] (b : ℕ) (hm : 0 < m) (X : ι → Point)
    (π : Perm ι) (c : ι → Paint) :
    ∃ G : Network (ι ⊕ ι) (Hub ι) b m, G.primary = adopted b m X c ∧
      G.weight = routeLaw π (send X c) (receive X π c) ∧
      G.tail = start (send X c) (receive X π c) ∧ G.root = (fun z => inl (inl z)) := by
  obtain ⟨f,hf,hi⟩ := choose_bunch m X c
  refine ⟨⟨adopted b m X c,first_thin _ _,start (send X c) (receive X π c),
    doubled π 1 1,_,route_unit _ _ _,route_uniform _ _ _,route_fixed _ _ _,hm,
    (fun z => inl (inl z)),(fun z i => inl (f z i)),?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro z hz i
    simp [start,send_on (hf _ hz.2 i).2,(hf _ hz.2 i).1]
  · intro x hx y hy i k he
    exact hi _ hx.2 _ hy.2 _ _ (Sum.inl.inj he)
  · intro x d hx hy g h
    refine ⟨inr (inl (x+step d)),port_count (some d) ?_,port_count none ?_⟩
    · intro i he
      have ht := hf x hx.2 (g,i)
      simp [start,land_on ht.2,ht.1,he,target]
    · intro i he
      have ht := hf (x+step d) hy.2 (h,i)
      simp [start,land_on ht.2,ht.1,he,target]


def chosen (c : ι → Paint) (d : Way) := Finset.univ.filter (fun i => c i = some d)

def layer (c : ι → Paint) (d : Way) := (chosen c d).image (Sum.inl (β:=ι))

def place (X : ι → Point) : ι ⊕ ι → Point := Sum.elim X X

structure Located (b j : ℕ) (X : ι → Point) (c : ι → Paint) (d : Way) (K : ℝ) : Prop where
  inside : ∀ i, c i = some d → X i ∈ descend b j 0
  limit : ∀ z ∈ descend b j 0, (((chosen c d).filter fun i => X i = z).card:ℝ) ≤ K

omit [DecidableEq ι] in
lemma chosen_mem {i : ι} : i ∈ chosen c d ↔ c i = some d := by simp [chosen]

lemma located_card (z : Point) :
    ((layer c d).filter fun i => place X i = z).card =
      ((chosen c d).filter fun i => X i = z).card := by
  rw [layer,Finset.filter_image,Finset.card_image_of_injective _ Sum.inl_injective]
  rfl

variable {π : Perm ι} {G : Network (ι ⊕ ι) (Hub ι) b m}

lemma left_out (ht : G.tail = start (send X c) (receive X π c))
    (hr : G.root = (fun z => inl (inl z))) {s : ι ⊕ ι} {z : Point} (hs : s ∈ outgoing G z) :
    ∃ i, s = inl i := by
  simp only [outgoing,Finset.mem_filter] at hs
  have he := hs.2
  rw [ht,hr] at he
  cases s with
  | inl i => exact ⟨i,rfl⟩
  | inr i => simp [start] at he

lemma tickets (ht : G.tail = start (send X c) (receive X π c))
    (hr : G.root = (fun z => inl (inl z))) (hu : Pay u) (hl : Located b j X c d K) :
    Tickets G j 0 (layer c d) (place X) K (tag u c d) := by
  refine ⟨fun τ s => (hu.tag_mem c d τ s).1,fun τ s => (hu.tag_mem c d τ s).2,?_,?_,?_,?_,?_⟩
  · rintro (i|i) hi τ
    · have hh : c i ≠ some d := fun e => hi
        (Finset.mem_image.mpr ⟨i,chosen_mem.mpr e,rfl⟩)
      simp [tag,hh]
    · rfl
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    exact hl.inside i (chosen_mem.mp hi)
  · intro z hz
    rw [located_card]
    exact hl.limit z hz
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    rw [ht,hr]
    simp [start,send_on (chosen_mem.mp hi),place]
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨fun τ => (hu.tag_mem _ _ τ _).1,fun τ => (hu.tag_mem _ _ τ _).2,?_⟩
    intro r h₁ t h₂
    obtain ⟨a,rfl⟩ := left_out ht hr h₁
    obtain ⟨a',rfl⟩ := left_out ht hr h₂
    exact tag_fixed u c d i a a'

end Bulk.Route.Braid
