module

public import Bulk.RelayFiber
public import Bulk.LayerVariance

/-! # A local shift on one coordinate of a product law -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset

variable {I A D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [AddCommGroup D]
variable {F : (I → A) → D} {s t : Set I} {d e : D} {w v : Pair (I → A)}

def Can (F : (I → A) → D) (s : Set I) (d : D) (K : ℝ) :=
  ∃ w, Holds F s d w ∧ ∀ b, cross w w b ≤ K

variable {K : ℝ}

theorem Can.mono (h : Can F s d K) (hs : s ⊆ t) : Can F t d K := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨w, hw.mono hs, hc⟩

theorem Can.rev (h : Can F s d K) : Can F s (-d) K := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨_, hw.rev, fun b => hc (!b)⟩

theorem Can.to_match (h : Can F s d K) : ∃ w, Match (fun x => F x + d) F K w := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨w,hw.pos,hw.mass,hc,hw.shift⟩

theorem av_update (i : I) (f : (I → A) → ℝ) :
    av f = av fun x : I → A => av fun y : A => f (Function.update x i y) := by
  have h := av_equiv (Layers.exchange i) (fun p : (I → A) × A => f p.1)
  rw [av_prod,av_prod] at h
  simpa only [av_const,Layers.exchange,Equiv.coe_fn_mk] using h.symm

theorem av_coord (i : I) (f : A → ℝ) :
    av (fun x : I → A => f (x i)) = av f := by
  rw [av_update i]
  simp only [Function.update_self,av_const]

def total (f : I → A → D) (x : I → A) := ∑ i, f i (x i)

theorem total_update (f : I → A → D) (i : I) (x : I → A) (y : A) :
    total f (Function.update x i y) = f i y + ∑ j ∈ univ.erase i, f j (x j) := by
  rw [total,← add_sum_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg (f i y + ·) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

theorem can_single {f : I → A → D} (i : I)
    {u : Pair A} (h : Match (fun y => f i y + d) (f i) K u) :
    Can (total f) {i} d K := by
  let p : Pair (I → A) := fun b x => u b (x i)
  refine ⟨p,⟨fun b x => h.pos b (x i),fun b => (av_coord i (u b)).trans (h.mass b),
    fun b x y he => congrArg (u b) (he i rfl),?_⟩,fun b => ?_⟩
  · intro r g hir hg l
    have hx (x : I → A) (a : A) : g (Function.update x i a) = g x := by
      refine hg _ _ fun j hj => Function.update_of_ne ?_ _ _
      rintro rfl
      exact Set.disjoint_left.mp hir rfl hj
    rw [av_update i, av_update i (fun x => p true x * g x * l (total f x))]
    refine av_congr fun x => ?_
    let c := ∑ j ∈ univ.erase i, f j (x j)
    have he := h.move fun z => g x * l (z + c)
    simp only [p,Function.update_self,hx,total_update,mul_assoc]
    simp only [add_right_comm (f i _) d c] at he
    exact he
  · exact (av_coord i (fun a => u b a * u b a)).trans_le (h.cost b)

section Shift

variable {Y : Type*} [Fintype Y] {G : Y → D}

theorem Match.equiv {X : Type*} [Fintype X] {P Q : X → D} {u : Pair X}
    (h : Match P Q K u) (e : Y ≃ X) :
    Match (P ∘ e) (Q ∘ e) K (fun b => u b ∘ e) where
  pos b y := h.pos b _
  mass b := (av_equiv e _).trans (h.mass b)
  cost b := (av_equiv e (fun x => u b x * u b x)).trans_le (h.cost b)
  move g := (av_equiv e (fun x => u false x * g (P x))).trans
    ((h.move g).trans (av_equiv e (fun x => u true x * g (Q x))).symm)

theorem Match.map {X D' : Type*} [Fintype X] {P Q : X → D'} {u : Pair X}
    (h : Match P Q K u) (e : D' → D) :
    Match (e ∘ P) (e ∘ Q) K u :=
  ⟨h.pos,h.mass,h.cost,fun g => h.move (g ∘ e)⟩

variable [Nonempty Y] [DecidableEq D]

def overlap (G : Y → D) (d : D) :=
  ∑ z ∈ univ.image G, √(law G z * law G (z+d))

theorem affinity_shift (G : Y → D) (d : D) :
    affinity (univ.image (fun y => G y + d) ∪ univ.image G) (fun y => G y + d) G =
      overlap G d := by
  let P (y : Y) := G y + d
  have him : univ.image P = (univ.image G).image (· + d) := by rw [image_image]; rfl
  unfold affinity
  refine Eq.trans (sum_subset (subset_union_left (s₂ := univ.image G)) ?_).symm ?_
  · intro z hz he
    rw [law_zero P z he]
    simp
  · change (∑ z ∈ univ.image P, √(law P z * law G z)) = _
    rw [him,sum_image (by exact (add_left_injective d).injOn)]
    refine sum_congr rfl fun z _ => ?_
    simp only [law,slice,P,add_left_inj]

theorem overlap_match (G : Y → D) (d : D) {a : ℝ} (ha : 0 < a)
    (he : a ≤ overlap G d) : ∃ u, Match (fun y => G y + d) G (1/a^2) u := by
  rw [← affinity_shift] at he
  exact match_of_affinity (fun y => mem_union_left _ (mem_image_of_mem _ (mem_univ y)))
    (fun y => mem_union_right _ (mem_image_of_mem _ (mem_univ y))) ha he

theorem match_overlap (G : Y → D) (d : D) {u : Pair Y} (hK : 0 < K)
    (h : Match (fun y => G y + d) G K u) : 1/(2*K) ≤ overlap G d := by
  rw [← affinity_shift]
  exact h.le_affinity (fun y => mem_union_left _ (mem_image_of_mem _ (mem_univ y)))
    (fun y => mem_union_right _ (mem_image_of_mem _ (mem_univ y))) hK

end Shift

end Bulk.Relay
