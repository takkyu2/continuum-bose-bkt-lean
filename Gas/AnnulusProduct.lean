-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from ChoiceCoins for complex observables on disjoint annuli, 2026.
module

public import Gas.AnnulusNoise
public import Gas.Detect
public import BoseGas2D.Gas.ChoiceCoins

/-! # Multiplication of the contractions of disjoint sets of edges -/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace BoseGas2D.Gas.RingTest
open Planar Currents Phase Choice

variable {n M : ℕ} [NeZero n]

theorem average (m : Mask n) (F : Coins n M → ℂ) :
    ∑ q : Coins n M × Coins n M, F (glue m q.2 q.1) =
      Fintype.card (Coins n M) * ∑ c, F c := by
  have hi : Function.Involutive fun q : Coins n M × Coins n M => (glue m q.1 q.2, glue m q.2 q.1) :=
    fun q => Prod.ext (glue_glue m _ _) (glue_glue m _ _)
  have h := Equiv.sum_comp hi.toPerm fun q : Coins n M × Coins n M => F q.2
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [Fintype.sum_prod_type]
    simp

def outside (S : Finset (Edge n)) (m : Mask n) : Mask n :=
  fun e => if e ∈ S then true else m e

theorem fixed (S : Finset (Edge n)) (m : Mask n) (c c' : Coins n M) :
    current m (glue (keep S m) c' c) =
      current (keep S m) c + current (outside S m) c' := by
  funext e
  by_cases he : e ∈ S <;> cases h : m e <;> simp [current,glue,keep,outside,he,h]

theorem line_add (z : Edge n → ℝ) (X Y : Edge n → ℤ) :
    lineSum z (X+Y) = lineSum z X + lineSum z Y := by
  simp [lineSum,mul_add,sum_add_distrib]

theorem combine {S : Finset (Edge n)} {m : Mask n} {z : Edge n → ℝ} {q r : ℝ}
    (hs : holds M z (keep S m) q) (ht : holds M z (outside S m) r) (hr : 0 ≤ r) :
    holds M z m (q*r) := by
  intro g hg
  have h := Contracts.product hs ht hr g hg
  have hd (c c' : Coins n M) :
      line z (keep S m) c * line z (outside S m) c' =
        line z m (glue (keep S m) c' c) := by
    unfold line
    rw [fixed,line_add,wave_add]
  have he (c c' : Coins n M) :
      divergence (current (keep S m) c) + divergence (current (outside S m) c') =
        divergence (current m (glue (keep S m) c' c)) := by rw [fixed,divergence_add]
  simp only [hd,he] at h
  rw [average _ (fun c => line z m c * g (divergence (current m c))),Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Fintype.card_prod,Nat.cast_mul,
    mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (total_pos (n := n) (M := M))).mp h

theorem commute {S T : Finset (Edge n)} (hst : Disjoint S T) (m : Mask n) :
    keep S (outside T m) = keep S m := by
  funext e
  by_cases h : e ∈ S
  · simp [keep,outside,h,disjoint_left.mp hst h]
  · simp [keep,h]

theorem product (x : Vertex n) (z : Edge n → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (s : Finset ℕ) (m : Mask n)
    (hs : ∀ l ∈ s, holds M z (keep (annulus l x) m) q) :
    holds M z m (q^s.card) := by
  induction s using Finset.induction_on generalizing m with
  | empty => simpa using holds_one M z m
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ']
    refine combine (hs i (mem_insert_self _ _)) (ih _ ?_) (pow_nonneg hq _)
    intro j hj
    have hd : Disjoint (annulus j x) (annulus i x) := by
      rcases lt_or_gt_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) with h | h
      · exact separate h _
      · exact (separate h _).symm
    rw [commute hd]
    exact hs j (mem_insert_of_mem hj)

end BoseGas2D.Gas.RingTest
