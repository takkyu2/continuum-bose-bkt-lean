module

public import Bulk.RareArmsKernel

/-! # The bosonic trace of a kernel with one distinguished coordinate

Symmetrization acts on one end only. The projected inner product still satisfies
Cauchy-Schwarz. A factor may pass around the trace if it is equivariant.
-/

@[expose] public section
noncomputable section
open MeasureTheory Equiv
open scoped ENNReal Nat
namespace Bulk.Half
open RareArms Chessboard

variable {S : Type} [MeasurableSpace S] {ν : Measure S} {n : ℕ}

abbrev Matrix (ν : Measure S) (n : ℕ) := Ker (confM ν n)

def Invariant (A : Matrix ν n) :=
  ∀ (π : Perm (Fin n)) X Y, A.1 (X ∘ π) (Y ∘ π) = A.1 X Y

def tr (A : Matrix ν n) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), ∫⁻ X, A.1 X (X ∘ π) ∂confM ν n

def project (A : Matrix ν n) (Y X : Fin n → S) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), A.1 Y (X ∘ π)

lemma project_perm (A : Matrix ν n) (π : Perm (Fin n)) (Y X : Fin n → S) :
    project A Y (X ∘ π) = project A Y X := by
  unfold project
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft π) (fun σ => A.1 Y (X ∘ σ)))

lemma project_meas (A : Matrix ν n) {X : Type*} [MeasurableSpace X] {f g : X → Fin n → S}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => project A (f x) (g x) := by
  unfold project
  exact (Finset.measurable_fun_sum _ fun π _ =>
    A.measurable_comp hf (measurable_relabel π hg)).const_mul _

variable [SigmaFinite ν]

lemma Invariant.mul {A B : Matrix ν n} (ha : Invariant A) (hb : Invariant B) :
    Invariant (A * B) := by
  intro π X Y
  rw [Chessboard.mul_apply,Chessboard.mul_apply,← lintegral_relabel π]
  exact lintegral_congr fun W => by rw [ha π,hb π]

lemma tr_rotate {G : Matrix ν n} (hG : Invariant G) (A : Matrix ν n) :
    tr (A * G) = tr (G * A) := by
  unfold tr
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Chessboard.mul_apply]
  have h (X : Fin n → S) :
      (∫⁻ Y, A.1 X Y * G.1 Y (X ∘ π) ∂confM ν n) =
      ∫⁻ Y, G.1 Y X * A.1 X (Y ∘ π) ∂confM ν n := by
    rw [← lintegral_relabel π]
    exact lintegral_congr fun Y => by rw [hG π,mul_comm]
  simp_rw [h]
  rw [lintegral_lintegral_swap]
  exact ((G.measurable_comp measurable_snd measurable_fst).mul
    (A.measurable_comp measurable_fst (measurable_relabel π measurable_snd))).aemeasurable

lemma tr_star (A B : Matrix ν n) :
    tr (star A * B) = ∫⁻ X, ∫⁻ Y, project A Y X * project B Y X ∂confM ν n ∂confM ν n := by
  have hm (π : Perm (Fin n)) : Measurable fun q : (Fin n → S) × (Fin n → S) =>
      A.1 q.2 q.1 * B.1 q.2 (q.1 ∘ π) :=
    (A.measurable_comp measurable_snd measurable_fst).mul
      (B.measurable_comp measurable_snd (measurable_relabel π measurable_fst))
  have he : tr (star A * B) =
      ∫⁻ X, ∫⁻ Y, A.1 Y X * project B Y X ∂confM ν n ∂confM ν n := by
    simp only [tr,Chessboard.mul_apply,star_apply]
    rw [← lintegral_finsetSum _ fun π _ => (hm π).lintegral_prod_right', ← lintegral_const_mul _
      (Finset.measurable_fun_sum _ fun π _ => (hm π).lintegral_prod_right')]
    refine lintegral_congr fun X => ?_
    have hx (π : Perm (Fin n)) : Measurable fun Y : Fin n → S =>
        A.1 Y X * B.1 Y (X ∘ π) := (hm π).comp measurable_prodMk_left
    rw [← lintegral_finsetSum _ fun π _ => hx π,
      ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hx π)]
    exact lintegral_congr fun Y => by rw [project,← Finset.mul_sum,mul_left_comm]
  have hx (π : Perm (Fin n)) : Measurable fun q : (Fin n → S) × (Fin n → S) =>
      A.1 q.2 (q.1 ∘ π) * project B q.2 q.1 :=
    (A.measurable_comp measurable_snd (measurable_relabel π measurable_fst)).mul
      (project_meas B measurable_snd measurable_fst)
  have ha (π : Perm (Fin n)) : tr (star A * B) =
      ∫⁻ X, ∫⁻ Y, A.1 Y (X ∘ π) * project B Y X ∂confM ν n ∂confM ν n := by
    rw [he,← lintegral_relabel π]
    simp_rw [project_perm]
  rw [← sum_perm_const n (tr (star A * B)),Finset.sum_congr rfl fun π _ => ha π,
    ← lintegral_finsetSum _ fun π _ => (hx π).lintegral_prod_right',
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => (hx π).lintegral_prod_right')]
  refine lintegral_congr fun X => ?_
  have hy (π : Perm (Fin n)) : Measurable fun Y : Fin n → S =>
      A.1 Y (X ∘ π) * project B Y X := (hx π).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun π _ => hy π,
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hy π)]
  exact lintegral_congr fun Y => by rw [← Finset.sum_mul,← mul_assoc]; rfl

lemma tr_cs (A B : Matrix ν n) :
    tr (star A * B) ^ 2 ≤ tr (star A * A) * tr (star B * B) := by
  have ha : Measurable fun q : (Fin n → S) × (Fin n → S) => project A q.2 q.1 :=
    project_meas A measurable_snd measurable_fst
  have hb : Measurable fun q : (Fin n → S) × (Fin n → S) => project B q.2 q.1 :=
    project_meas B measurable_snd measurable_fst
  have h := sq_lintegral_mul_le ((confM ν n).prod (confM ν n)) ha hb
  have h₁ := lintegral_prod (μ := confM ν n) (ν := confM ν n) _ (ha.mul hb).aemeasurable
  have h₂ := lintegral_prod (μ := confM ν n) (ν := confM ν n) _ (ha.mul ha).aemeasurable
  have h₃ := lintegral_prod (μ := confM ν n) (ν := confM ν n) _ (hb.mul hb).aemeasurable
  simp only [Pi.mul_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃] at h
  rw [tr_star,tr_star,tr_star]
  exact h

end Bulk.Half
