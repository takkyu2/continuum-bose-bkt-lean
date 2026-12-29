module

public import Bulk.RouteBunch
public import Bulk.RouteUniform

/-! # From availability of four destinations to the full network estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route



open Block Wire Classical Sum
open BoseGas2D.Gas (orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j : ℕ}


open Net

def adopted (b m : ℕ) (X : ι → Point) (c : ι → Paint) :=
  prune b allSites (short m X c)

abbrev Hub (ι : Type) := (Point ⊕ ι) ⊕ (Point ⊕ ι)

lemma realization [Nonempty ι] (b : ℕ) (hm : 0 < m) (X : ι → Point)
    (π : Perm ι) (c : ι → Paint) :
    ∃ G : Network (ι ⊕ ι) (Hub ι) b m, G.primary = adopted b m X c ∧
      G.weight = routeLaw π (send X c) (receive X π c) := by
  obtain ⟨f,hf,hi⟩ := choose_bunch m X c
  refine ⟨⟨adopted b m X c,first_thin _ _,start (send X c) (receive X π c),
    doubled π 1 1,_,route_unit _ _ _,route_uniform _ _ _,route_fixed _ _ _,hm,
    (fun z => inl (inl z)),(fun z i => inl (f z i)),?_,?_,?_⟩,rfl,rfl⟩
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

def size (b m j : ℕ) (X : ι → Point) (c : ι → Paint) :=
  (leaves b (adopted b m X c) j 0).card

def power (π : Perm ι) (f g : ι → Point ⊕ ι) :=
  avg (shuffle f) fun α => avg (shuffle g) fun β => longest (β * π * α)

theorem route_bound [Nonempty ι] {J K : ℕ} {a p q : ℝ} (hp : Plan b J a p q K)
    (j : ℕ) (X : ι → Point) (π : Perm ι) (c : ι → Paint) :
    8*((2^(6*J):ℕ):ℝ) * size b (2^(6*J)) j X c ≤
      2 * power π (send X c) (receive X π c) + ((2^(6*J):ℕ):ℝ) * vol b j := by
  obtain ⟨G,hg,hw⟩ := realization b (by positivity : 0 < (2:ℕ)^(6*J)) X π c
  have h1 := hp.cycle G j 0
  unfold potential sites cap at h1
  rw [hg,hw,route_eval] at h1
  have h2 := (shuffle_unit (send X c)).mono (fun α =>
    (shuffle_unit (receive X π c)).mono fun β =>
      doubled_count π α β (winner G (doubled π α β) Finset.univ))
  simp_rw [avg_left] at h2
  unfold size power
  unfold peak at h1
  linarith only [h1,h2]

end Bulk.Route
