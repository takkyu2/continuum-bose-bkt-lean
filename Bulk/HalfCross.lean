module

public import Bulk.HalfTrace
public import Bulk.HalfSectors

/-! # Inserting a local kernel majorant on either side of a midpoint -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal Nat
namespace Bulk.Half
open RareArms Chessboard

variable {S V : Type} [MeasurableSpace S] {ν : Measure S} {n : ℕ}
  {s : V → Set S} {c : ℝ≥0∞}

/-- The envelope is evaluated at the arriving configuration in all comparisons. -/
def Envelope (s : V → Set S) (G : Matrix ν n) (U : Fin n → Matrix ν n) (c : ℝ≥0∞) :=
  ∀ (a : V) (i : Fin n) (Y Z : Fin n → S), Y i ∈ s a → Z i ∈ s a →
    (∀ k, k ≠ i → Y k = Z k) → ∀ X, G.1 Y X ≤ c * (U i).1 Z X

lemma Envelope.mul {G : Matrix ν n} {U : Fin n → Matrix ν n} [SigmaFinite ν]
    (h : Envelope s G U c) (R : Matrix ν n) :
    Envelope s (G * R) (fun i => U i * R) c := by
  intro a i Y Z hy hz he X
  rw [Chessboard.mul_apply,Chessboard.mul_apply,← lintegral_const_mul (f:=fun W => (U i).1 Z W * R.1 W X) _
    (((U i).measurable_comp measurable_const measurable_id).mul
    (R.measurable_comp measurable_id measurable_const))]
  exact lintegral_mono fun W => by
    rw [← mul_assoc]
    exact mul_le_mul_left (h a i _ _ hy hz he W) _

def line (G : Matrix ν n) (π : Perm (Fin n)) (X : Fin n → S) :=
  G.1 X (X ∘ π)

lemma line_meas (G : Matrix ν n) (π : Perm (Fin n)) : Measurable (line G π) :=
  G.measurable_comp measurable_id (measurable_relabel π measurable_id)

def moment (F : Perm (Fin (n+1)) → ℝ) (G : Matrix ν (n+1)) : ℝ≥0∞ :=
  ((n+1)! : ℝ≥0∞)⁻¹ * ∑ π, ENNReal.ofReal (F π) * ∫⁻ X, line G π X ∂confM ν (n+1)

def plain (G : Matrix ν n) (X : Fin n → S) := ∑ π, line G π X

def marked (F : Perm (Fin (n+1)) → ℝ) (G : Matrix ν (n+1)) (X : Fin (n+1) → S) :=
  ∑ π, ENNReal.ofReal (F π) * line G π X

lemma plain_meas (G : Matrix ν n) : Measurable (plain G) :=
  Finset.measurable_fun_sum _ fun π _ => line_meas G π

lemma marked_meas (F : Perm (Fin (n+1)) → ℝ) (G : Matrix ν (n+1)) : Measurable (marked F G) :=
  Finset.measurable_fun_sum _ fun π _ => (line_meas G π).const_mul _

lemma plain_tr (G : Matrix ν n) :
    (n ! : ℝ≥0∞)⁻¹ * ∫⁻ X, plain G X ∂confM ν n = tr G := by
  unfold plain
  rw [lintegral_finsetSum _ (fun π _ => line_meas G π)]
  rfl

lemma marked_tr (F : Perm (Fin (n+1)) → ℝ) (G : Matrix ν (n+1)) :
    ((n+1)! : ℝ≥0∞)⁻¹ * ∫⁻ X, marked F G X ∂confM ν (n+1) = moment F G := by
  unfold marked
  rw [lintegral_finsetSum _ (fun π _ => (line_meas G π).const_mul _)]
  simp_rw [lintegral_const_mul _ (line_meas G _)]
  rfl

variable [IsFiniteMeasure ν]
  {G R : Matrix ν (n+1)} {U : Fin (n+1) → Matrix ν (n+1)}

lemma line_mid (A : Matrix ν (n+1)) (ha : star A = A) (R : Matrix ν (n+1)) (X : Fin (n+1) → S)
    (π : Perm (Fin (n+1))) :
    (∫⁻ Y, A.1 Y X * (A*R).1 Y (X ∘ π) ∂confM ν (n+1)) = line (A*A*R) π X := by
  have h := Chessboard.mul_apply (star A) (A*R) X (X ∘ π)
  simp only [star_apply] at h
  rw [ha,← mul_assoc] at h
  exact h.symm

variable {F : Perm (Fin (n+1)) → ℝ} {k : ℕ} {a₀ : ℝ}

set_option maxHeartbeats 800000 in
lemma cross (hf : Estimate F k a₀) [Fintype V] [DecidableEq V] (hs : Partition ν s)
    (hg : Invariant G) (hr : Invariant R) (hgs : star G = G) (hu : ∀ i, star (U i) = U i)
    (he : Envelope s G U c) (X : Fin (n+1) → S) :
    k * marked F (G*G*R) X + 3 * ((n+1:ℕ):ℝ≥0∞) * plain (G*G*R) X ≤
      (ENNReal.ofReal a₀ + Fintype.card V) * plain (G*G*R) X +
      3 * ∑ i, c^2 * plain (U i * U i * R) X := by
  let A (Y) := G.1 Y X
  let B (π : Perm (Fin (n+1))) (Y) := (G*R).1 Y (X ∘ π)
  let M (i) (π : Perm (Fin (n+1))) (Y) :=
    c^2 * ((U i).1 Y X * (U i * R).1 Y (X ∘ π))
  have hA : Measurable A := G.measurable_comp measurable_id measurable_const
  have hB (π) : Measurable (B π) := (G*R).measurable_comp measurable_id measurable_const
  have hM (i π) : Measurable (M i π) :=
    (((U i).measurable_comp measurable_id measurable_const).mul
     ((U i*R).measurable_comp measurable_id measurable_const)).const_mul _
  have hp (π i j Y) : B π (Y ∘ swap i j) = B (π * swap i j) Y := by
    have h := hg.mul hr (swap i j) Y (X ∘ (π * swap i j : Perm (Fin (n+1))))
    have ht : (X ∘ (π * swap i j)) ∘ (swap i j) = X ∘ π := by
      funext k
      simp
    rw [ht] at h
    exact h
  have hl (v : Fin (n+1) → V) (π) : Local (s ∘ v) A (B π) (fun i => M i π) := by
    intro i Y Z hy hz hk
    have a := he (v i) i Y Z hy hz hk X
    have b := he (v i) i Z Z hz hz (fun _ _ => rfl) X
    have d := he.mul R (v i) i Y Z hy hz hk (X ∘ π)
    have e := he.mul R (v i) i Z Z hz hz (fun _ _ => rfl) (X ∘ π)
    simp only [Covers,M,A,B]
    rw [sq,mul_mul_mul_comm c c]
    exact ⟨mul_le_mul' a d,mul_le_mul' b d,mul_le_mul' b e⟩
  have hm (i π) :
      (∫⁻ Y, M i π Y ∂confM ν (n+1)) = c^2 * line (U i * U i * R) π X := by
    unfold M
    rw [lintegral_const_mul (f:=fun Y => (U i).1 Y X * (U i*R).1 Y (X ∘ π)) _ (((U i).measurable_comp measurable_id measurable_const).mul
      ((U i*R).measurable_comp measurable_id measurable_const)),line_mid _ (hu i)]
  have hw (π) : (∫⁻ Y, A Y * B π Y ∂confM ν (n+1)) = line (G*G*R) π X :=
    line_mid _ hgs _ _ _
  have h := midpoint_bound hf hs hA hB hM hp hl
  simp only [confM] at hm hw
  simpa only [hm,hw,← mul_sum,plain,marked] using h

end Bulk.Half
