module

public import Bulk.RelaySingle
public import Bulk.RelayPool

/-! # Propagating paired shifts through a sequence of disjoint coordinate sets -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset

variable {I A D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [AddCommGroup D]
variable {F : (I → A) → D} {s t : Set I} {d e : D} {w v : Pair (I → A)}

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {C K L : ℝ}

theorem Can.mul (hw : Can F s d K) (hv : Can F t e L) (hst : Disjoint s t) :
    Can F (s ∪ t) (d + e) (K * L) := by
  obtain ⟨w,hw,hk⟩ := hw
  obtain ⟨v,hv,hl⟩ := hv
  refine ⟨_,hw.mul hv hst,fun b => ?_⟩
  rw [cross_mul hw hw hv hv hst]
  exact mul_le_mul (hk _) (hl _) (hv.cross_nonneg hv _) ((hw.cross_nonneg hw b).trans (hk b))

theorem cheap (F : (I → A) → D) (s : Set I) : Can F s 0 1 :=
  ⟨1,identity F s, fun _ => by simp [cross]⟩

theorem shared {U : X → Set I} (hU : Pairwise (fun i j => Disjoint (U i) (U j)))
    {i j : X} (h : Holds F (U i) d w) (h' : Holds F (U j) e v)
    (h1 : ∀ b, cross w w b ≤ K) (h2 : ∀ b, cross v v b ≤ K) (b : Bool) :
    cross w v b ≤ bump K i j := by
  by_cases hij : i = j
  · simp only [bump,hij,ite_true]
    exact av_prod_le (h1 b) (h2 b)
  · rw [h.cross_one h' (hU hij)]
    simp [bump,hij]

def Front (F : (I → A) → D) (s : Set I) (g : X → D) (C K : ℝ) :=
  ∃ (a : Finset X) (f : X → Pair (I → A)), Wide a ∧
    (∀ i ∈ a, Holds F s (g i) (f i)) ∧
    ∀ i ∈ a, ∀ j ∈ a, ∀ b, cross (f i) (f j) b ≤ C * bump K i j

theorem front_zero (F : (I → A) → D) (s : Set I) {g : X → D} (hg : ∀ i, g i = 0)
    (hK : 1 ≤ K) : Front F s g 1 K := by
  refine ⟨univ,fun _ => 1,by unfold Wide; rw [card_univ]; omega,
    fun i _ => by rw [hg]; exact identity _ _,fun i _ j _ b => ?_⟩
  simp [cross,bump]
  split <;> linarith

theorem Front.mono {g : X → D} (h : Front F s g C K) (hst : s ⊆ t) (hL : C ≤ L)
    (hK : 0 ≤ K) : Front F t g L K := by
  obtain ⟨a,f,ha,hf,hc⟩ := h
  exact ⟨a,f,ha,fun i hi => (hf i hi).mono hst,fun i hi j hj b =>
    (hc i hi j hj b).trans (mul_le_mul_of_nonneg_right hL (bump_nonneg hK i j))⟩

theorem Front.finish {g : X → D} (h : Front F s g C 1) (hg : ∀ i, g i = d) :
    Can F s d C := by
  obtain ⟨a,f,ha,hf,hc⟩ := h
  have hpos : 0 < #a := by have := Fintype.card_pos (α := X); unfold Wide at ha; omega
  obtain ⟨i,hi⟩ := card_pos.mp hpos
  exact ⟨f i, hg i ▸ hf i hi, fun b => by simpa [bump] using hc i hi i hi b⟩

def link (F : (I → A) → D) (U V : Set I) (d e : D) (K L : ℝ) :=
  ∃ u v, d + u + v = e ∧ Can F U u K ∧ Can F V v L

theorem mean_le {a a' : Finset X} (ha : Many a) (ha' : Many a')
    {f : ↥a → Pair (I → A)} {f' : ↥a' → Pair (I → A)} (b : Bool)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ (i : ↥a) (j : ↥a'), cross (f i) (f' j) b ≤ L * bump K (i:X) (j:X)) :
    cross (blend f) (blend f') b ≤ L * (1 + 2 * K / Fintype.card X) := by
  haveI := ha.nonempty
  rw [cross_blend]
  refine av_le fun i => le_trans (av_mono (hf i)) ?_
  rw [mul_av]
  exact mul_le_mul_of_nonneg_left (avg_bump hK ha' _) hL

set_option maxHeartbeats 600000 in
theorem Front.step {g : X → D} {g' : Y → D}
    (h : Front F s g C K) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {U : X → Set I} {V : Y → Set I}
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hV : Pairwise fun i j => Disjoint (V i) (V j))
    (hs : Disjoint s (⋃ i, U i)) (ht : Disjoint (s ∪ ⋃ i, U i) (⋃ j, V j))
    (hr : av (fun i => av fun j => loss (link F (U i) (V j) (g i) (g' j) K L)) ≤ 1/16) :
    Front F ((s ∪ ⋃ i, U i) ∪ ⋃ j, V j) g' (C * (1 + 2 * (K*K) / Fintype.card X)) L := by
  classical
  obtain ⟨a,f,ha,hf,hc⟩ := h
  let r (i : X) (j : Y) := link F (U i) (V j) (g i) (g' j) K L
  have hall (i : X) (j : Y) (hij : r i j) :
      ∃ u v p q, g i + u + v = g' j ∧ Holds F (U i) u p ∧ Holds F (V j) v q ∧
        (∀ b, cross p p b ≤ K) ∧ ∀ b, cross q q b ≤ L := by
    obtain ⟨u,v,he,⟨p,hp,hk⟩,q,hq,hl⟩ := hij
    exact ⟨u,v,p,q,he,hp,hq,hk,hl⟩
  choose! u v p q hchoice using hall
  let z (j : Y) (i : ↥(pool a r j)) := f i * p i j * q i j
  let f' (j : Y) := blend (z j)
  have hu (i : X) : U i ⊆ ⋃ x, U x := Set.subset_iUnion _ i
  have hv (j : Y) : V j ⊆ ⋃ x, V x := Set.subset_iUnion _ j
  refine ⟨live a r,f',live_wide ha hr,fun j hj => ?_,fun j hj j' hj' b => ?_⟩
  · haveI := (live_many hj).nonempty
    apply holds_blend
    intro i
    obtain ⟨hi,hr⟩ := mem_pool.mp i.property
    obtain ⟨he,hp,hq,-⟩ := hchoice _ _ hr
    rw [← he]
    exact (((hf i hi).mul (hp.mono (hu i)) hs).mul (hq.mono (hv j)) ht)
  · have hm := live_many hj
    have hm' := live_many hj'
    have hh := bump_nonneg hL j j'
    refine (mean_le hm hm' b (f := z j) (f' := z j') (mul_nonneg hK hK)
      (mul_nonneg hC hh) ?_).trans_eq (by ring)
    intro i i'
    obtain ⟨hi,hr⟩ := mem_pool.mp i.property
    obtain ⟨hi',hr'⟩ := mem_pool.mp i'.property
    obtain ⟨-,hp,hq,hkp,hkq⟩ := hchoice _ _ hr
    obtain ⟨-,hp',hq',hkp',hkq'⟩ := hchoice _ _ hr'
    have hp1 := hp.mono (hu i)
    have hp2 := hp'.mono (hu i')
    have h1 := hf i hi
    have h2 := hf i' hi'
    unfold z
    rw [cross_mul (h1.mul hp1 hs) (h2.mul hp2 hs) (hq.mono (hv j)) (hq'.mono (hv j')) ht,
      cross_mul h1 h2 hp1 hp2 hs]
    have hpi := bump_nonneg hK (i : X) (i' : X)
    have h3 := mul_le_mul (hc i hi i' hi' b) (shared hU hp hp' hkp hkp' b)
      (hp.cross_nonneg hp' _) (mul_nonneg hC hpi)
    refine (mul_le_mul h3 (shared hV hq hq' hkq hkq' b) (hq.cross_nonneg hq' _)
      (mul_nonneg (mul_nonneg hC hpi) hpi)).trans_eq ?_
    rw [← bump_mul]
    ring

end Bulk.Relay
