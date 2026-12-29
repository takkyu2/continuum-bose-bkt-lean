module

public import Bulk.SurgeChernoff

/-! # Expanding the fault bound in the two distinct sources of missing sites -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

def schedule (b t : ℕ) (p : ℝ) : Rule :=
  if h : Sound b t p then h.ruin_rate.2.choose else 0

def fee (b t : ℕ) (p : ℝ) (U : Finset Point) := schedule b t p (part p U)

lemma Sound.spec (h : Sound b t p) :
    Localized (region b (height t)) (schedule b t p) ∧
    (∀ X, ruin b t X ≤ schedule b t p (test X)) ∧
    schedule b t p (fun T => (2*p)^T.card) ≤ bill b t := by
  rw [schedule,dite_eq_left h]
  exact h.ruin_rate.2.choose_spec

lemma Sound.fee_nn (h : Sound b t p) (U : Finset Point) :
    0 ≤ fee b t p U := h.spec.1.nonneg (part_nn h.nn U)

lemma flags_eq (b t : ℕ) (p : ℝ) (f : Finset Point → ℝ) :
    schedule b t p (addFlags (region b (height t)) p f) =
      ∑ U ∈ (region b (height t)).powerset, fee b t p U * f U := by
  have he : addFlags (region b (height t)) p f =
      ∑ U ∈ (region b (height t)).powerset, f U • part p U := by
    funext T
    simp [addFlags,Finset.sum_apply,mul_comm]
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun U _ => by rw [map_smul,smul_eq_mul,fee,mul_comm]

theorem Sound.fee_bound (h : Sound b t p) :
    ∑ U ∈ (region b (height t)).powerset, fee b t p U * p^U.card ≤ bill b t := by
  rw [← flags_eq b t p (fun U => p^U.card)]
  exact (h.spec.1 _ _ (fun _ ht => (addFlags_exp ht p).le)).trans h.spec.2.2

lemma Sound.total {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (h : Sound b t p)
    (hw : UnitLaw w) (X : Ω → Point → Prop) (F : Point → Prop)
    (hf : ∀ T ⊆ region b (height t), chance w (fun ω => ∀ z ∈ T, X ω z) ≤
      addFlags (region b (height t)) p (test F) T) :
    avg w (fun ω => ruin b t (X ω)) ≤
      ∑ U ∈ (region b (height t)).powerset, fee b t p U * test F U := by
  rw [← flags_eq]
  have hl := h.spec.1 (∑ ω, w ω • test (X ω)) (addFlags (region b (height t)) p (test F)) (fun T ht => by
    rw [Finset.sum_apply]
    exact hf T ht)
  rw [map_sum] at hl
  refine (hw.mono (fun ω => h.spec.2.1 (X ω))).trans (le_trans (le_of_eq ?_) hl)
  simp only [avg,map_smul,smul_eq_mul]

end Bulk.Surge
