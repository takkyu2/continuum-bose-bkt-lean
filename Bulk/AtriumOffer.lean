module

public import Bulk.AtriumCost
public import Bulk.AtriumWindow

/-! # Summing all old and new cells at a fixed replacement point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atrium
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}
open Dial
variable {D₁ κ₀ : ℝ}
open Arcade


def moveMass (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r s H : ℝ) (l : ℕ)
    (E : Paths m j) (G : Finset (Fin n)) (X Y : Fin n → Space)
    (σ : Perm (Fin n)) (z : Space) :=
  ∑ π : Perm (Fin n), ∑ i ∈ G, Lane.mass ha v L h r s H l E G X (Function.update Y (π i) z) σ π

lemma many (hG : Grid g L B P) (z : Space) (w : ℝ≥0∞) :
    (∑ u : Vertex g, if torusNorm L (z - Dial.site P u) < 23*B then w else 0) ≤
      ENNReal.ofReal count * w := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (seen hG z)) _

lemma old (hG : Grid g L B P) (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞)
    (h r s H : ℝ) (l : ℕ) (E : Paths m j) (X Y : Fin n → Space) (σ : Perm (Fin n)) (z : Space) :
    (∑ u : Vertex g, cutMass ha v L h r s H B P l E G X Y σ u z) ≤
      ENNReal.ofReal count * moveMass ha v L h r s H l E G X Y σ z := by
  unfold cutMass moveMass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun π _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => many hG _ _

lemma average (hG : Grid g L B P) (z : Space) (f : Vertex g → ℝ≥0∞)
    (hu : ∀ u, z ∈ Metric.ball (Dial.site P u) B → f u ≤ K) :
    (∑ u : Vertex g, window B P u z * f u) ≤ K := by
  have he := mul_le_mul_left (one hG z) K
  rw [sum_mul,one_mul] at he
  refine le_trans (sum_le_sum fun u _ => ?_) he
  by_cases ht : z ∈ Metric.ball (Dial.site P u) B
  · exact mul_le_mul_right (hu _ ht) _
  simp [window,ht]

lemma offer (hh : Room L r b D G U₁ U₂ σ) (hD : 0 ≤ D)
    (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q (Arcade.limit D)) (l : ℕ)
    (hr : 0 < r) (hl : r ≤ L) (hH : 0 < H) (E : Paths m j) (z : Space) :
    (∑ u : Vertex g, ∑ w : Vertex g, window B P w z *
      due F.toFit q B P l E G U₁ U₂ σ u w) ≤
      ENNReal.ofReal count * moveMass ha v L h r s H l E G U₁ U₂ σ z +
        cost L h r H b k E U₂ z * ((Fintype.card (Vertex g):ℝ≥0∞) *
          ∑ π, Lane.mass ha v L h r s H l E G U₁ U₂ σ π) := by
  by_cases he : Clear L b z U₂ ∧ hazard L h r (k+1) z E ≤ H
  · refine le_add_right (le_trans (sum_le_sum fun u _ => average hG z _ ?_)
      (old hG ha v h r s H l E U₁ U₂ σ z))
    exact fun w hw => hh.pay hD hG ht F l hr hl he.1 (within L hw) he.2
  have hu := expensive hH he
  refine le_add_left (le_trans ?_ (le_mul_of_one_le_left' hu))
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => average hG z _ fun _ _ =>
    Arcade.upper hG ht F l (hh.valid (limit_ge hD))

end Bulk.Atrium
