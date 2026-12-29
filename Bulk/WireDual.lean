module

public import Bulk.WireSlice

/-! # A dual estimate conditional on a fixed active edge set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {P R : Finset ι} {f : Perm ι → ι → ℝ}

def CycleTest (f : Perm ι → ι → ℝ) :=
  (∀ π i, f π (π i) = f π i) ∧ (∀ π i, |f π i| ≤ 1)

def field (w : Perm ι → ℝ) (P R : Finset ι) (f : Perm ι → ι → ℝ) (i : ι) :=
  avg (slice w P R) (fun π => f π i)

lemma UniformAt.slice_second (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π)
    (hm : 0 < mass w P R) (hf : CycleTest f) {x : ι → ℝ}
    (hc : Centered (split v R) x) (hs : Supported R x) :
    avg (slice w P R) (fun π => (∑ i, f π i * x i)^2) ≤ P.card * ∑ i, x i^2 := by
  let y := fun S : Finset ι => if S = R then x else 0
  have h1 (S) : Centered (split v S) (y S) := by
    by_cases he : S = R
    · subst S; simpa [y] using hc
    · simp [y,he,Centered]
  have h2 (S) : Supported S (y S) := by
    by_cases he : S = R
    · subst S; simpa [y] using hs
    · simp [y,he,Supported]
  have h3 (π : Perm ι) : w π * (∑ i, f π i * y (active π P) i)^2 =
      law w P R π * (∑ i, f π i * x i)^2 := by
    by_cases h : active π P = R <;> simp [y,law,h]
  have h4 (π : Perm ι) : w π * ∑ i, y (active π P) i^2 =
      law w P R π * ∑ i, x i^2 := by
    by_cases h : active π P = R <;> simp [y,law,h]
  have h5 := hw.compare hn P y h1 h2 f hf.1 hf.2
  simp_rw [h3,h4] at h5
  rw [← Finset.sum_mul] at h5
  rw [avg_slice,div_le_iff₀ hm,mul_assoc,mul_comm _ (mass w P R)]
  exact h5

theorem UniformAt.slice_dot (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π)
    (hm : 0 < mass w P R) (hf : CycleTest f) {x : ι → ℝ}
    (hc : Centered (split v R) x) (hs : Supported R x) :
    (∑ i, field w P R f i * x i)^2 ≤ P.card * ∑ i, x i^2 := by
  refine le_trans ?_ (hw.slice_second hn hm hf hc hs)
  refine le_trans ?_ ((slice_unit hn hm).sq _)
  simp only [field,avg,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end Bulk.Wire
