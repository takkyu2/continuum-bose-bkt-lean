module

public import Bulk.FluxFold
public import Bulk.FluxLoose

/-! # Exchange on fixed lifts, with a test chosen by the total winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}

variable {V : Type} [Fintype V] [DecidableEq V] {s : V → Set Space}
  {G R : Cover (n+1)} {U : Fin (n+1) → Cover (n+1)} {c₀ : ℝ≥0∞} {F : Test (n+1)}

lemma lift_bound (hf : ∀ w, Estimate (F w) k a) (hs : Partition (box L) s)
    (hg : Invariant G) (hr : Invariant R) (he : Envelope s G U c₀)
    (X : Fin (n+1) → Space) (b d : Lifts (n+1)) :
    k * (∑ π, ENNReal.ofReal (F ((∑ i, d i) + ∑ i, b i) π) *
        weight L G (G*R) X π b d) +
      3 * ((n+1:ℕ):ℝ≥0∞) * (∑ π, weight L G (G*R) X π b d) ≤
      (ENNReal.ofReal a + Fintype.card V) * (∑ π, weight L G (G*R) X π b d) +
      3 * ∑ i, ∑ π, c₀^2 * weight L (U i) (U i*R) X π b d := by
  let A (Y) := G.1 Y (addLift L (-d) X)
  let B (π : Perm (Fin (n+1))) (Y) := (G*R).1 Y (addLift L b X ∘ π)
  let M (i) (π : Perm (Fin (n+1))) (Y) :=
    c₀^2 * ((U i).1 Y (addLift L (-d) X) * (U i * R).1 Y (addLift L b X ∘ π))
  have hA : Measurable A := G.measurable_comp measurable_id measurable_const
  have hB (π) : Measurable (B π) := (G*R).measurable_comp measurable_id measurable_const
  have hM (i π) : Measurable (M i π) :=
    (((U i).measurable_comp measurable_id measurable_const).mul
     ((U i*R).measurable_comp measurable_id measurable_const)).const_mul _
  have hp (π i j Y) : B π (Y ∘ swap i j) = B (π * swap i j) Y := by
    have h := hg.mul hr (swap i j) Y (addLift L b X ∘ (π * swap i j : Perm (Fin (n+1))))
    rw [show (addLift L b X ∘ (π * swap i j : Perm (Fin (n+1)))) ∘ swap i j =
        addLift L b X ∘ π by funext i; simp] at h
    exact h
  have hl (v : Fin (n+1) → V) (π) : Local (s ∘ v) A (B π) (fun i => M i π) := by
    intro i Y Z hy hz hk
    have e := he (v i) i Y Z hy hz hk (addLift L (-d) X)
    have f := he (v i) i Z Z hz hz (fun _ _ => rfl) (addLift L (-d) X)
    have g := he.mul R (v i) i Y Z hy hz hk (addLift L b X ∘ π)
    have h := he.mul R (v i) i Z Z hz hz (fun _ _ => rfl) (addLift L b X ∘ π)
    simp only [Covers,M,A,B]
    rw [sq,mul_mul_mul_comm c₀ c₀]
    exact ⟨mul_le_mul' e g,mul_le_mul' f g,mul_le_mul' f h⟩
  have hm (i π) : (∫⁻ Y, M i π Y ∂confM (box L) (n+1)) =
      c₀^2 * weight L (U i) (U i*R) X π b d := by
    have hm' : Measurable fun Y =>
        (U i).1 Y (addLift L (-d) X) * (U i*R).1 Y (addLift L b X ∘ π) :=
      ((U i).measurable_comp measurable_id measurable_const).mul
        ((U i*R).measurable_comp measurable_id measurable_const)
    exact lintegral_const_mul _ hm'
  have h := midpoint_bound (hf ((∑ i, d i) + ∑ i, b i)) hs hA hB hM hp hl
  simp only [confM] at hm
  simp only [hm] at h
  exact h

lemma order_sum {I J : Type} [Fintype I] (f : J → I → ℝ≥0∞) :
    (∑' j, ∑ i, f j i) = ∑ i, ∑' j, f j i := by
  have h : (∑' j, ∑' i, f j i) = ∑' i, ∑' j, f j i := tsum_comm
  simpa only [tsum_fintype] using h

def observe (L : ℝ) (F : Test n) (G : Cover n) (X : Fin n → Space) :=
  ∑ π, point L G X π (fun w => ENNReal.ofReal (F w π))

lemma cross (hf : ∀ w, Estimate (F w) k a) (hs : Partition (box L) s)
    (hL : 0 < L) (hg : Invariant G) (hr : Invariant R)
    (hgs : star G = G) (hus : ∀ i, star (U i) = U i)
    (hgp : Periodic L G) (hrp : Periodic L R) (hup : ∀ i, Periodic L (U i))
    (he : Envelope s G U c₀) (X : Fin (n+1) → Space) :
    k * observe L F (G*G*R) X + 3 * ((n+1:ℕ):ℝ≥0∞) * plain (wrap L (G*G*R)) X ≤
      (ENNReal.ofReal a + Fintype.card V) * plain (wrap L (G*G*R)) X +
      3 * ∑ i, c₀^2 * plain (wrap L (U i * U i * R)) X := by
  have h := tsum_le_tsum fun b => tsum_le_tsum fun d =>
    lift_bound hf hs hg hr he X b d
  simp only [tsum_add,ENNReal.tsum_mul_left,order_sum,
    fold_one hL hgp hgs (hgp.mul hrp),fold_one hL (hup _) (hus _) ((hup _).mul hrp),← mul_sum] at h
  simp only [mul_assoc,observe,plain,fold_point hL hgp hgs (hgp.mul hrp)]
  rw [← mul_sum]
  simpa only [mul_assoc] using h

end Bulk.Half.Flux
