module

public import Bulk.FibreBase

/-! # Midpoint exchange for one prescribed winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


def fixed (L : ℝ) (w : Wind) (A B : Cover n) (X : Fin n → Space) (π : Perm (Fin n))
    (b d : Lifts n) := pick w ((∑ i, d i) + ∑ i, b i) * weight L A B X π b d

lemma fold_fixed (hL : 0 < L) (hg : Periodic L G) (hs : star G = G) (hr : Periodic L R)
    (w : Wind) (X : Fin n → Space) (π : Perm (Fin n)) :
    (∑' b, ∑' d, fixed L w G R X π b d) = line (slice L (G*R) w) π X :=
  (fold_point hL hg hs hr X π (pick w)).symm

variable {V : Type} [Fintype V] [DecidableEq V] {s : V → Set Space}
  {G R : Cover (n+1)} {U : Fin (n+1) → Cover (n+1)} {c₀ : ℝ≥0∞} {F : Perm (Fin (n+1)) → ℝ}

lemma pick_bound (hf : Estimate F k a) (w : Wind) (hs : Partition (box L) s)
    (hg : Invariant G) (hr : Invariant R) (he : Envelope s G U c₀)
    (X : Fin (n+1) → Space) (b d : Lifts (n+1)) :
    k * (∑ π, ENNReal.ofReal (F π) *
        fixed L w G (G*R) X π b d) +
      3 * ((n+1:ℕ):ℝ≥0∞) * (∑ π, fixed L w G (G*R) X π b d) ≤
      (ENNReal.ofReal a + Fintype.card V) * (∑ π, fixed L w G (G*R) X π b d) +
      3 * ∑ i, ∑ π, c₀^2 * fixed L w (U i) (U i*R) X π b d := by
  by_cases h : w = (∑ i, d i) + ∑ i, b i
  · simpa only [fixed,pick,ite_eq_left h,one_mul] using
      (lift_bound (F:=fun _ => F) (fun _ => hf) hs hg hr he X b d)
  · simp [fixed,pick,h]

lemma crossing (hf : Estimate F k a) (hs : Partition (box L) s)
    (hL : 0 < L) (hg : Invariant G) (hr : Invariant R)
    (hgs : star G = G) (hus : ∀ i, star (U i) = U i)
    (hgp : Periodic L G) (hrp : Periodic L R) (hup : ∀ i, Periodic L (U i))
    (he : Envelope s G U c₀) (w : Wind) (X : Fin (n+1) → Space) :
    k * marked F (slice L (G*G*R) w) X + 3 * ((n+1:ℕ):ℝ≥0∞) * plain (slice L (G*G*R) w) X ≤
      (ENNReal.ofReal a + Fintype.card V) * plain (slice L (G*G*R) w) X +
      3 * ∑ i, c₀^2 * plain (slice L (U i*U i*R) w) X := by
  have h := tsum_le_tsum fun b => tsum_le_tsum fun d =>
    pick_bound hf w hs hg hr he X b d
  simp only [tsum_add,ENNReal.tsum_mul_left,order_sum,
    fold_fixed hL hgp hgs (hgp.mul hrp),fold_fixed hL (hup _) (hus _) ((hup _).mul hrp)] at h
  simpa only [mul_assoc,marked,plain,mul_sum] using h

end Bulk.Half.Fibre
