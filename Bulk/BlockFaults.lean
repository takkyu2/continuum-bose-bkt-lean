module

public import Bulk.BlockSample
public import Bulk.WireEvent

/-! # Joint missing-site estimates imply doubly exponential box estimates -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open Wire Classical

variable {b j : ℕ} {M : Mask} {x : Point}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {F : Ω → Point → Prop}
    {p q : ℝ} {S : Finset Point}

def Faults (w : Ω → ℝ) (F : Ω → Point → Prop) (b : ℕ) (S : Finset Point) (p : ℝ) :=
  ∀ T ⊆ S, Spaced b T → chance w (fun ω => ∀ z ∈ T, F ω z) ≤ p^T.card

def Lost (b : ℕ) (M : Mask) (F : Ω → Point → Prop) (j : ℕ) (x : Point) (ω : Ω) :=
  M j x ∧ ¬prune b M (F ω) j x

lemma Faults.drop (h : Faults w F b S p) (hw : UnitLaw w)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hq : (b:ℝ)^6 * p ≤ q)
    (hin : leaves b M j x ⊆ S) :
    chance w (Lost b M F j x) ≤ q^(2^j) := by
  let A := (choices b j x).filter fun T => Sample b j x T ∧ T ⊆ S
  have ha : A.card ≤ (b^6)^(2^j) := by
    refine (Finset.card_filter_le _ _).trans ((choices_card _ _ _).trans ?_)
    exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
  have hl (ω) (he : Lost b M F j x ω) : ∃ T ∈ A, ∀ z ∈ T, F ω z := by
    obtain ⟨T,h₁,h₂,h₃⟩ := discarded he.1 he.2
    exact ⟨T,Finset.mem_filter.mpr ⟨h₁.1,h₁,h₂.trans hin⟩,h₃⟩
  refine (hw.union_est (fun T ω => ∀ z ∈ T, F ω z) hl).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => p^(2^j)) ?_) ?_
  · intro T ht
    obtain ⟨_,hs,he⟩ := Finset.mem_filter.mp ht
    exact (h _ he hs.2.1).trans (le_of_eq (by rw [hs.2.2.1]))
  · rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show (A.card:ℝ) ≤ ((b:ℝ)^6)^(2^j) by exact_mod_cast ha) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hq _

def FailAt (b : ℕ) (M : Mask) (F : Ω → Point → Prop)
    (S : Finset Point) (k : ℕ) (z : Point) (ω : Ω) :=
  ∃ y, z ∈ descend b k y ∧ leaves b M k y ⊆ S ∧ Lost b M F k y ω

def FailAbove (b : ℕ) (M : Mask) (F : Ω → Point → Prop)
    (S : Finset Point) (j k : ℕ) (z : Point) (ω : Ω) :=
  ∃ i ∈ Finset.Icc k j, FailAt b M F S i z ω

lemma Faults.at_site (h : Faults w F b S p) (hw : UnitLaw w)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hq : (b:ℝ)^6 * p ≤ q)
    (M : Mask) (j : ℕ) (z : Point) :
    chance w (FailAt b M F S j z) ≤ q^(2^j) := by
  by_cases he : ∃ y, z ∈ descend b j y ∧ leaves b M j y ⊆ S
  · obtain ⟨y,hy,hin⟩ := he
    refine le_trans ?_ (h.drop hw hb hp hq hin)
    refine hw.chance_mono fun ω hh => ?_
    obtain ⟨t,ht,_,h1⟩ := hh
    exact (descend_unique ht hy) ▸ h1
  · have h0 : 0 ≤ q := le_trans (by positivity) hq
    rw [impossible w (p := FailAt b M F S j z)
      (fun _ h' => by obtain ⟨y,h1,h2,_⟩ := h'; exact he ⟨y,h1,h2⟩)]
    positivity

end Bulk.Block
