module

public import Bulk.BeaconMoment

/-! # A bound on lost marks at a specified leg, including its own contribution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}
    {i t : Fin n} {A E σ : Finset (Fin n)}


def crowd (i : Fin n) (S σ : Finset (Fin n)) := chosen i σ * ((σ ∩ S).card:ℝ)

lemma crowd_le (ha : 0 ≤ α) (hb : α ≤ 1) (i : Fin n) (S : Finset (Fin n)) :
    avg (markWeight α) (crowd i S) ≤ α * (1 + α * S.card) := by
  have h := marks_unit (n:=n) ha hb
  have h1 (σ : Finset (Fin n)) : crowd i S σ = ∑ t ∈ S, chosen i σ * chosen t σ := by
    unfold crowd
    rw [← Finset.mul_sum]
    simp [chosen,Finset.inter_comm]
  rw [funext h1,avg_sum _ S (fun t σ => chosen i σ * chosen t σ)]
  have h2 (t : Fin n) : avg (markWeight α) (fun σ => chosen i σ * chosen t σ) ≤
      (if t = i then α else 0) + α^2 := by
    by_cases he : t = i
    · subst t
      have hi (σ) : chosen i σ * chosen i σ = chosen i σ := by
        unfold chosen;split <;> norm_num
      simp only [hi,first h,ite_true]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [two h (Ne.symm he),ite_eq_right he,zero_add]
  refine le_trans (Finset.sum_le_sum fun t _ => h2 t) ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  split <;> linarith

lemma capped_le {S A E : Finset (Fin n)} {f : Finset (Fin n) → Finset (Fin n)}
    (ha : 0 ≤ α) (hb : α ≤ 1) (hK : (0:ℝ) < K) (hδ : 2*(1+α*C) ≤ K * δ)
    (hA : (A.card:ℝ) ≤ C) (hE : (E.card:ℝ) ≤ C)
    (hi : i ∈ S)
    (hf : ∀ σ, i ∈ σ ∩ S → (σ ∩ A).card ≤ K → (σ ∩ E).card ≤ K → i ∈ f σ) :
    (1-δ)*α ≤ avg (markWeight α) (fun σ => chosen i (f σ)) := by
  have h := marks_unit (n:=n) ha hb
  have ht (σ) : K * chosen i σ ≤ K * chosen i (f σ) + (crowd i A σ + crowd i E σ) := by
    by_cases hu : i ∈ σ
    · unfold crowd chosen
      rw [ite_eq_left hu,one_mul,one_mul,mul_one]
      by_cases hv : i ∈ f σ
      · rw [ite_eq_left hv,mul_one];exact le_add_of_nonneg_right (by positivity)
      rw [ite_eq_right hv,mul_zero,zero_add]
      by_cases hx : (σ ∩ A).card ≤ K
      · have hn : K < (σ ∩ E).card := lt_of_not_ge fun h' => hv
          (hf σ (Finset.mem_inter.mpr ⟨hu,hi⟩) hx h')
        exact (Nat.cast_le.mpr hn.le).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
      exact (Nat.cast_le.mpr (le_of_not_ge hx)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    simp only [crowd,chosen,ite_eq_right hu,mul_zero,zero_mul,add_zero]
    split <;> positivity
  have h1 := h.mono ht
  rw [avg_left,first h,avg_add,avg_left,avg_add] at h1
  have h2 := (crowd_le ha hb i A).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA ha)) ha)
  have h3 := (crowd_le ha hb i E).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE ha)) ha)
  apply le_of_mul_le_mul_left _ hK
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hδ ha]

end Bulk.Glow
