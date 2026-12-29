module

public import Bulk.ForgeScale

/-! # A bound for all terminals at a single phase -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}


def bill (β u b M D : ℝ) (i w : Fin n) := D*share β u i w + D*share β u w i +
  if i = w then scale b M D * root (age β u i) else 0

lemma bill_nn (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β) (hd : 0 ≤ D) (hs : 0 < b)
    (hm : 0 < M) (i w : Fin n) : 0 ≤ bill β u b M D i w := by
  unfold bill
  have hh (i w : Fin n) := share_nn hb hu hu' i w
  refine add_nonneg (add_nonneg (mul_nonneg hd (hh _ _)) (mul_nonneg hd (hh _ _))) ?_
  split
  · exact mul_nonneg (scale_nn hs hm hd) (root_pos (age_nn hb hu hu' i)).le
  exact le_rfl

lemma heat (hb : 0 < β) (hu : 0 ≤ u) (hu' : u ≤ β)
    (hL : 2*√(1+n*β) < L) (hs : 0 < b) (hl : b ≤ L)
    (hm : 0 < M) (hd : (S.card:ℝ) ≤ D) (i w : Fin n)
    (hp : ∀ l ∈ S, ∀ a ∈ S, l ≠ a → b ≤ torusNorm L (X l-X a))
    (hx : ∀ l ∈ S, b ≤ torusNorm L (X l - source β u w x y)) :
    ∑ l ∈ S, hop L (age β u i+(age β u w+1)) (source β u i x y) (X l) ≤
      ENNReal.ofReal (bill β u b M D i w) := by
  have ht (i : Fin n) : 2*√(1+age β u i) < L :=
    lt_of_le_of_lt (by gcongr;exact age_le hb hu i) hL
  have hn := age_nn (n:=n) hb hu hu'
  have hd' := (Nat.cast_nonneg S.card).trans hd
  by_cases he : i = w
  · subst w
    refine (scaled (hn i) (ht i) hs hl hm hd hp hx).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [bill,ite_eq_left rfl]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hd' (share_nn hb hu hu' _ _))
      (mul_nonneg hd' (share_nn hb hu hu' _ _)))
  have hq (l) (hl : l ∈ S) := ticket_bound hb hu hu' hL hs (x:=x) (y:=y)
    (x':=X l-source β u w x y+x) (y':=X l-source β u w x y+y)
    (by simpa using hx l hl) (by simpa using hx l hl) i w
  have hz (l) (hl : l ∈ S) :
      hop L (age β u i+(age β u w+1)) (source β u i x y) (X l) ≤
        ENNReal.ofReal (ticket β u b i w) := by
    have h := hq l hl
    have he : source β u w (X l-source β u w x y+x) (X l-source β u w x y+y) = X l := by
      unfold source;split <;> abel
    rwa [he] at h
  refine (sum_le_sum hz).trans ?_
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hd
    (ticket_nn hb hu hu' b i w)).trans_eq ?_)
  rw [bill,ticket,ite_eq_right he,ite_eq_right he];ring

end Bulk.Forge
