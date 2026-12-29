module

public import Bulk.AtriumDue

/-! # A comparison for the whole collection of distinct ordered sites -/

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


def score (g : ℕ) [NeZero g] (p : ℕ) (η κ₀ : ℝ) (F : Finset (Vertex g)) :=
  ∑ x : Vertex g, ∑ y : Vertex g, if x = y then 0 else
    ENNReal.ofReal (worstMean η F (Spur.gain p κ₀ x y))

lemma score_mono (hη : 0 ≤ η) {A₁ A₂ : Finset (Vertex g)} (h : A₁ ⊆ A₂) :
    score g p η κ₀ A₂ ≤ score g p η κ₀ A₁ := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : x = y
  · simp [hx]
  simp only [ite_eq_right hx]
  exact ENNReal.ofReal_le_ofReal (Meter.more hη h (fun _ => Spur.gain_nn))

lemma combine {X : Type} [Fintype X] (F : X → Finset (Vertex g))
    (w : X → ℝ≥0∞) (Y : Vertex g → Vertex g → ℝ≥0∞)
    (hh : ∀ x y, x ≠ y → (∑ i, ENNReal.ofReal (worstMean η (F i)
      (Spur.gain p κ₀ x y)) * w i) ≤ Y x y + Y y x) :
    (∑ i, score g p η κ₀ (F i) * w i) ≤ 2 * ∑ x, ∑ y, Y x y := by
  have he : 2 * (∑ x, ∑ y, Y x y) = ∑ x, ∑ y, (Y x y + Y y x) := by
    simp only [sum_add_distrib,two_mul]
    exact congrArg (_ + ·) sum_comm
  rw [he]
  simp only [score,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  by_cases ht : x = y
  · simp [ht]
  simp only [ite_eq_right ht]
  exact hh _ _ ht

lemma comparison (hh : Room L r b D G U₁ U₂ σ) (hD : 0 ≤ D)
    (hG : Grid g L B P) (ht : 45*B ≤ s*√(duration h a))
    (F : Loose ha v C R L h r s A H b q (Arcade.limit D)) (l : ℕ)
    (hr : 0 < r) (hl : r ≤ L) (hH : 0 < H) (hm : m ≤ n) (E : Paths m j)
    (htm : Terms p c s C A H q η ε) (hκ : 0 < κ₀) :
    volume B * (∑ π, score g p η κ₀ (erase g (Lane.short c
        (pool L B (Avenue.center P) G U₁ U₂ π))) * Lane.mass ha v L h r s H l E G U₁ U₂ σ π) ≤
      2 * (ENNReal.ofReal count * (∫⁻ z, moveMass ha v L h r s H l E G U₁ U₂ σ z ∂Half.box L) +
        charge g n k j h H b * ∑ π, Lane.mass ha v L h r s H l E G U₁ U₂ σ π) := by
  refine le_trans ?_ (mul_le_mul_right (sum_due hh hD hG ht F l hr hl hH hm E) _)
  rw [mul_left_comm 2]
  exact mul_le_mul_right (combine _ _ _ fun _ _ hn =>
    cuts hG ht F l (hh.valid (limit_ge hD)) htm hn hκ) _

end Bulk.Atrium
