module

public import Bulk.TallyLeft

/-! # The multiscale construction uses only painted starts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tally
open Block Wire Route Classical Sum
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ} {π α β : Perm ι}
    {W T : Finset ι} {X : ι → Point} {c : ι → Paint}
open Net


lemma network [Nonempty ι] (b : ℕ) (hm : 0 < m) (X : ι → Point)
    (π : Perm ι) (c : ι → Paint) :
    ∃ G : Network (ι ⊕ ι) (Hub ι) b m, G.primary = adopted b m X c ∧
      G.weight = routeLaw π (send X c) (receive X π c) ∧
      ∀ z, G.primary 0 z → ∀ l, ∃ u, G.label z l = inl u ∧ c u ≠ none := by
  obtain ⟨f,hf,hi⟩ := choose_bunch m X c
  refine ⟨⟨adopted b m X c,first_thin _ _,start (send X c) (receive X π c),
    doubled π 1 1,_,route_unit _ _ _,route_uniform _ _ _,route_fixed _ _ _,hm,
    (fun z => inl (inl z)),(fun z i => inl (f z i)),?_,?_,?_⟩,rfl,rfl,?_⟩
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

  · intro z hz l
    exact ⟨f z l,rfl,by rw [(hf _ hz.2 l).2];simp⟩

lemma selected {G : Network (ι ⊕ ι) (Hub ι) b m}
    (hl : ∀ z, G.primary 0 z → ∀ l, ∃ u, G.label z l = inl u ∧ c u ≠ none)
    (R : Finset (ι ⊕ ι)) (j : ℕ) :
    ∀ k ∈ pool G R j 0, ∃ u, k = inl u ∧ c u ≠ none := by
  intro k hk
  obtain ⟨z,hz,l,rfl⟩ := labels_mem.mp (Finset.mem_inter.mp hk).1
  exact hl z (kept_primary hz) l

end Bulk.Tally
