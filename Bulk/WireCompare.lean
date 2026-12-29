module

public import Bulk.WireActive

/-! # A cycle comparison on the random graph remaining after exposure -/

@[expose] public section
noncomputable section

open Equiv Matrix
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {V : Type*} {v : ι → V} {w : Perm ι → ℝ} {P : Finset ι}

def Supported (R : Finset ι) (x : ι → ℝ) : Prop := ∀ i ∉ R, x i = 0

lemma active_balance (π : Perm ι) (P : Finset ι)
    (x f : ι → ℝ) (hx : Supported (active π P) x) (hf : ∀ i, f (π i) = f i) :
    ∑ i, f i * x i =
      ∑ i ∈ P, f i * suffix π (P ∪ (active π P)ᶜ) x (π i) := by
  let R := active π P
  let g (i : ι) := if i ∈ R then f i else 0
  have hg (i : ι) : g (π i) = g i := by simp only [g,R,stable_active π P i,hf]
  have hc : Covered π (P ∪ Rᶜ) := (active_eq_iff.mp rfl).2.2
  have he : ∑ i, f i * x i = ∑ i, g i * x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ R
    · simp [g,hi]
    · simp [g,hi,hx i hi]
  rw [he,hc.balance x g hg,Finset.sum_union (Finset.disjoint_left.mpr (fun i hi he =>
    Finset.mem_compl.mp he (pins_active π P hi)))]
  have hh : ∑ i ∈ Rᶜ, g i * suffix π (P ∪ Rᶜ) x (π i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [g,Finset.mem_compl.mp hi])
  rw [hh,add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [g,R,ite_eq_left (pins_active π P hi)]

/-- No sign restriction on the score, and no restriction on how the bounded cycle test is chosen. -/
theorem UniformAt.compare (hw : UniformAt v w) (hn : ∀ π, 0 ≤ w π) (P : Finset ι)
    (x : Finset ι → ι → ℝ)
    (hc : ∀ R, Centered (split v R) (x R)) (hz : ∀ R, Supported R (x R))
    (f : Perm ι → ι → ℝ)
    (hf : ∀ π i, f π (π i) = f π i) (hb : ∀ π i, |f π i| ≤ 1) :
    ∑ π, w π * (∑ i, f π i * x (active π P) i)^2 ≤
      (P.card:ℝ) * ∑ π, w π * ∑ i, x (active π P) i ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.active_arcs hn P x hc) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [active_balance π P _ _ (hz _) (hf π),mul_left_comm (P.card:ℝ)]
  refine mul_le_mul_of_nonneg_left
    ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hn π)
  calc
    _ ≤ ∑ _i ∈ P, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f π i)) (hb π i) 2
    _ = _ := by simp

end Bulk.Wire
