module

public import Bulk.NetPicks

/-! # Parameter bounds and a permanent set of pins -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


structure Budget (b m : ℕ) (a p q : ℝ) (K : ℕ) : Prop where
  wide : Wide b a
  growth : 2 ≤ a
  ppos : 0 < p
  qpos : 0 < q
  half : q ≤ 1/2
  fault : (b:ℝ)^6 * (8*p)^8 ≤ q
  price : 7*q ≤ p^4
  enough : 4608 * fee b a ≤ m * q^2
  large : 72 ≤ K * q^2
  fits : K ≤ 4*m

variable {K : ℕ}

lemma Budget.anchor_pos (h : Budget b m a p q K) : 0 < K := by
  by_contra! he
  have he' := Nat.eq_zero_of_le_zero he
  have := h.large
  norm_num [he'] at this

structure Anchor (G : Network ι V b m) (j : ℕ) (x : Point) (K : ℕ)
    (A : Finset Point) (E : Finset ι) : Prop where
  sample : Sample b j x A
  on : A ⊆ sites G j x
  pins : Pack G A K E

lemma Anchor.card (h : Anchor G j x K A E) : E.card = K * 2^j := by
  rw [h.pins.card,h.sample.2.2.1]

lemma Budget.choose (h : Budget b m a p q K) (G : Network ι V b m)
    (hx : G.primary j x) : ∃ A E, Anchor G j x K A E := by
  obtain ⟨A,ha,hs⟩ := G.thin.thick.sample h.wide.size hx
  obtain ⟨E,he⟩ := exists_pack (G := G) (fun _ h => site_primary (G := G) (hs h)) h.fits
  exact ⟨A,E,ha,hs,he⟩

lemma Budget.bpos (h : Budget b m a p q K) : 1 ≤ b := le_trans (by decide) h.wide.size

lemma Rare.lost (h : Rare G (sites G j x) p E) (hb : Budget b m a p q K)
    {z : Point} (hz : z ∈ sites G j x) :
    chance G.weight (fun π => z ∉ retained G (active π E) j x) ≤ 2*q :=
  (h.defects (fun _ he => site_primary he)).lost_leaf G.unit hb.bpos
    (by have := hb.ppos;positivity) hb.fault hb.half hz (Finset.Subset.refl _)

end Bulk.Net
