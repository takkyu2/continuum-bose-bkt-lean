module

public import Bulk.ForgePack

/-! # Two length scales for equal-period contacts -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Forge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}
open Inward
variable {S : Finset ι} {X Y : ι → Space} {M z₀ : ℝ}


def scale (b M D : ℝ) := 1024*Packing.K/b^3*M + D*Packing.K/M^2

lemma scale_nn (hb : 0 < b) (hm : 0 < M) (hd : 0 ≤ D) : 0 ≤ scale b M D := by
  unfold scale; have := Packing.K_pos; positivity

lemma scaled (ht : 0 ≤ t) (hL : 2*√(1+t) < L) (hb : 0 < b) (hl : b ≤ L)
    (hm : 0 < M) (hd : (S.card:ℝ) ≤ D)
    (hs : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (X i-X l))
    (hx : ∀ i ∈ S, b ≤ torusNorm L (X i-x)) :
    ∑ i ∈ S, hop L (t+(t+1)) x (X i) ≤ ENNReal.ofReal (scale b M D * root t) := by
  have hk := Packing.K_pos
  have hz : 0 < √(1+t) := by positivity
  have hd' := (Nat.cast_nonneg S.card).trans hd
  unfold scale root
  rcases le_total (√(1+t)) M with he|he
  · apply le_trans (packed (by positivity) hb hl hs hx)
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_one_div,le_div_iff₀ hz]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans (sum_le_sum fun i _ => hop_peak (u:=t+(t+1)) hL ht (by linarith) x (X i)) ?_
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [peak,show (S.card:ℝ) * (Packing.K / (√(1+t))^3) =
    ((S.card:ℝ)*Packing.K/(√(1+t))^2) * (1/√(1+t)) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (by gcongr : (S.card:ℝ)*Packing.K/(√(1+t))^2 ≤ D*Packing.K/M^2)
    (le_add_of_nonneg_left (by positivity))

end Bulk.Forge
