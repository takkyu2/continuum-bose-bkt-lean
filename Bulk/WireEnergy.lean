module

public import Bulk.WireColor

/-! # Absorption and the quadratic variation across every retained edge -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {P T R : Finset ι} {σ : Perm ι}

/-- Input i is always routed to an output at the head of i.
A reference routing σ specifies the heads, including loops and repeated edges. -/
def Fixed (v : ι → V) (w : Perm ι → ℝ) (σ : Perm ι) : Prop :=
  ∀ π, w π ≠ 0 → ∀ i, v (π i) = v (σ i)

def send (w : Perm ι → ℝ) (P T R : Finset ι) (i : ι) :=
  ∑ π, law w P R π * ink π P T (π i)

lemma send_eq (w : Perm ι → ℝ) (ht : T ⊆ P) (R : Finset ι) (i : ι) :
    send w P T R i = if i ∈ P then (if i ∈ T then mass w P R else 0) else color w P T R i := by
  simp only [send,ink_step _ ht,color,mass]
  split_ifs <;> simp

lemma UniformAt.send_dot (hw : UniformAt v w) (hs : Fixed v w σ)
    (ht : T ⊆ P) (hr : Stable σ R) :
    ∑ i, send w P T R i * color w P T R (σ i) = ∑ i, color w P T R i ^ 2 := by
  let g := color w P T R
  have he (π : Perm ι) : ∑ i, law w P R π * ink π P T (π i) * g (σ i) =
      ∑ i, law w P R π * ink π P T i * g i := by
    by_cases hu : law w P R π = 0
    · simp [hu]
    have hn : w π ≠ 0 ∧ active π P = R := by
      unfold law at hu
      split at hu <;> grind
    have hh : Stable π R := (active_eq_iff.mp hn.2).2.1
    refine Fintype.sum_bijective π π.bijective _ _ fun i => ?_
    by_cases hi : i ∈ R
    · rw [show g (σ i) = g (π i) from
          hw.color_eq ht ((hr i).mpr hi) ((hh i).mpr hi) (hs π hn.1 i).symm]
    · have hz : ink π P T (π i) = 0 := ink_support π ht _ (by rw [hn.2,hh i];exact hi)
      simp [hz]
  change ∑ i, send w P T R i * g (σ i) = ∑ i, g i ^ 2
  have hh (i : ι) : g i ^ 2 = ∑ π, law w P R π * ink π P T i * g i := by
    rw [← Finset.sum_mul,pow_two]; rfl
  simp only [send,Finset.sum_mul,hh]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun π _ => he π

lemma send_energy (w : Perm ι → ℝ) (ht : T ⊆ P) (R : Finset ι) :
    (∑ i, send w P T R i ^ 2) + ∑ i ∈ P, color w P T R i ^ 2 =
      (∑ i, color w P T R i ^ 2) + (T.card:ℝ) * mass w P R ^ 2 := by
  have hl (i : ι) : send w P T R i ^ 2 + (if i ∈ P then color w P T R i ^ 2 else 0) =
      color w P T R i ^ 2 + if i ∈ T then mass w P R ^ 2 else 0 := by
    rw [send_eq w ht]
    have hp : i ∈ T → i ∈ P := fun hi => ht hi
    split_ifs <;> first | ring1 | grind
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hl i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter] at hs
  simpa using hs

lemma UniformAt.conservation (hw : UniformAt v w) (hs : Fixed v w σ)
    (ht : T ⊆ P) (hr : Stable σ R) :
    (∑ i, (send w P T R i - color w P T R (σ i))^2) +
      ∑ i ∈ P, color w P T R i ^ 2 = (T.card:ℝ) * mass w P R ^ 2 := by
  have h1 := hw.send_dot hs ht hr
  have h2 := send_energy w ht R
  have h3 : ∑ i, color w P T R (σ i)^2 = ∑ i, color w P T R i^2 :=
    Equiv.sum_comp σ fun i => color w P T R i^2
  simp_rw [sub_sq,mul_assoc (2:ℝ)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h1,h3]
  linarith

theorem UniformAt.energy (hw : UniformAt v w) (hs : Fixed v w σ)
    (ht : T ⊆ P) (hr : Stable σ R) :
    (∑ i, (color w P T R i - color w P T R (σ i))^2) +
      ∑ i ∈ P, color w P T R i ^ 2 ≤ 9 * T.card * mass w P R ^ 2 := by
  let g := color w P T R
  let f := send w P T R
  have he (i : ι) : (g i - g (σ i))^2 ≤
      2 * (f i - g (σ i))^2 + (if i ∈ P then 4 * g i^2 else 0) +
      (if i ∈ T then 4 * mass w P R ^ 2 else 0) := by
    have h1 : f i = if i ∈ P then (if i ∈ T then mass w P R else 0) else g i := send_eq w ht _ _
    have hp : i ∈ T → i ∈ P := fun hi => ht hi
    rw [h1]
    by_cases hi : i ∈ P
    · by_cases hj : i ∈ T
      · simp only [hi,hj,↓reduceIte]
        nlinarith [sq_nonneg (g i + mass w P R),
          sq_nonneg (g i - 2 * mass w P R + g (σ i))]
      · simp only [hi,hj,↓reduceIte]
        nlinarith [sq_nonneg (g i + g (σ i))]
    · simp only [hi,mt hp hi,↓reduceIte]
      nlinarith [sq_nonneg (g i - g (σ i))]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
    ← Finset.sum_filter] at h1
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 := hw.conservation hs ht hr
  have h3 : 0 ≤ ∑ i, (f i - g (σ i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ P, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ i, (g i - g (σ i))^2) + ∑ i ∈ P, g i ^ 2 ≤ _
  change (∑ i, (f i - g (σ i))^2) + ∑ i ∈ P, g i ^ 2 = _ at h2
  nlinarith

end Bulk.Wire
