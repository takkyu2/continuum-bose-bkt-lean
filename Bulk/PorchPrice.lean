module

public import Bulk.PorchPoint

/-! # A summable phase weight independent of the number of time slices -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}


def price (h b : ℝ) (n : ℕ) (u : Fin (j+1)) :=
  h * ∑ i : Fin n, limit b (age (duration h j) (phase h u) i)

def total (δ : ℝ) := Packing.K * (4/√(1/2) + 64/δ)

lemma total_pos (hd : 0 < δ) : 0 < total δ := by
  unfold total;have := Packing.K_pos;positivity

lemma price_nn (hh : 0 < h) (hb : 0 < b) (n : ℕ) (u : Fin (j+1)) : 0 ≤ price h b n u :=
  mul_nonneg hh.le (sum_nonneg fun _ _ => limit_nn _ _ hb)

lemma price_le (hh : 0 < h) (hf : h ≤ 1/2) (hb : 0 < b)
    (ht : n*duration h j*d ≤ 1) (hδ : 0 < δ) (he : δ ≤ d*b^3) :
    (∑ u : Fin (j+1), price h b n u) ≤ total δ := by
  simp only [price,limit,← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,total]
  rw [mul_left_comm h,mul_add h]
  refine mul_le_mul_of_nonneg_left (add_le_add (phase_envelope hh hf n j) ?_) Packing.K_pos.le
  have he' : n*duration h j*δ ≤ b^3 := by
    refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)*duration h j from
      mul_nonneg (by positivity) (duration_pos hh j).le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ht
  rw [le_div_iff₀ hδ]
  unfold duration at he'
  field_simp
  nlinarith only [he']

end Bulk.Porch
