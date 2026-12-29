module

public import Bulk.GlowScore

/-! # Global mark yield with a cost for the actual occupancies of the exceptional boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Glow
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D : ℝ}
    {P Q : Arms n j} {B : Place n}
    {i t : Fin n} {A E σ : Finset (Fin n)}


lemma mean_eq (ha : 0 ≤ X.α) (hb : X.α ≤ 1) (q : ℝ) (P Q : Arms n j) (B : Place n) :
    mean X q P Q B = retain q * ENNReal.ofReal (∑ i, score X P Q B i) := by
  have he : ∑ i, score X P Q B i = avg (markWeight X.α)
      (fun σ => ((robust X σ P Q B).card:ℝ)) := by
    unfold score
    rw [← avg_sum _ _ (fun i σ => chosen i (robust X σ P Q B))]
    simp [chosen]
  rw [he,avg,ENNReal.ofReal_sum_of_nonneg (fun σ _ => mul_nonneg
      (Marks.markWeight_nonneg ha hb σ) (Nat.cast_nonneg _)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ENNReal.ofReal_mul (Marks.markWeight_nonneg ha hb σ),ENNReal.ofReal_natCast,paid,mul_left_comm]

variable [NeZero X.N]

def waste (X : Par) [NeZero X.N] (ρ c C : ℝ) (P Q : Arms n j) (B : Place n) (x : Cell X.N) : ℝ :=
  if ¬ ready X ρ c C P Q B x then (box X P x).card else 0

lemma waste_nn (x : Cell X.N) : 0 ≤ waste X ρ c C P Q B x := by
  unfold waste
  split <;> positivity

lemma saved (hL : 0 < X.L) (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ) (hd : δ ≤ 1)
    (hρ : 0 ≤ ρ) (hs : 0 < X.s) (hd0 : 0 ≤ δ) (hc : 4*c ≤ δ) (P Q : Arms n j) (B : Place n) :
    (1-δ)*X.α*n ≤ (∑ i, score X P Q B i) + (1-δ)*X.α *
      ∑ x, (δ*(ρ*X.s^3) + waste X ρ c C P Q B x) := by
  have h0 := mul_nonneg (sub_nonneg.mpr hd) ha
  have hp : 0 ≤ ρ*X.s^3 := by positivity
  have h1 (x : Cell X.N) :
      (∑ _i ∈ box X P x, (1-δ)*X.α) ≤ (∑ i ∈ box X P x, score X P Q B i) +
        (1-δ)*X.α * (δ*(ρ*X.s^3) + waste X ρ c C P Q B x) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    by_cases hx : ready X ρ c C P Q B x
    · refine (sum_local_score hL hν ha hb hK hδ hd hx).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hc hp).trans (le_add_of_nonneg_right (waste_nn x))) h0)
    rw [waste,ite_eq_left hx]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => score_nn ha hb P Q B i) ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) h0
  have h2 := Finset.sum_le_sum (s:=Finset.univ) fun x _ => h1 x
  unfold box at h2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_fiberwise Finset.univ (fun i => boxOf X.L X.N (P i 0)),
    Finset.sum_fiberwise Finset.univ (fun i => boxOf X.L X.N (P i 0)),
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_comm] at h2
  exact h2

def share (X : Par) (q δ : ℝ) := retain q * ENNReal.ofReal ((1-δ)*X.α)

def bill (X : Par) [NeZero X.N] (ρ c C δ : ℝ) (P Q : Arms n j) (B : Place n) (x : Cell X.N) :=
  ENNReal.ofReal (δ*(ρ*X.s^3)) + ENNReal.ofReal (waste X ρ c C P Q B x)

lemma pointwise (hL : 0 < X.L) (hν : X.ν/2 < 1) (ha : 0 ≤ X.α) (hb : X.α ≤ 1)
    (hK : (0:ℝ) < X.K) (hδ : 2*(1+X.α*(C*(ρ*X.s^3))) ≤ X.K*δ) (hd : δ ≤ 1)
    (hρ : 0 ≤ ρ) (hs : 0 < X.s) (hd0 : 0 ≤ δ) (hc : 4*c ≤ δ) (q : ℝ)
    (P Q : Arms n j) (B : Place n) :
    share X q δ * n ≤ mean X q P Q B + share X q δ * ∑ x, bill X ρ c C δ P Q B x := by
  have ht := ENNReal.ofReal_le_ofReal (saved hL hν ha hb hK hδ hd hρ hs hd0 hc P Q B)
  have h0 := mul_nonneg (sub_nonneg.mpr hd) ha
  have h1 : 0 ≤ δ*(ρ*X.s^3) := by positivity
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => score_nn ha hb P Q B i)
    (mul_nonneg h0 (Finset.sum_nonneg fun x _ => add_nonneg h1 (waste_nn x))),
    ENNReal.ofReal_mul h0,ENNReal.ofReal_natCast,ENNReal.ofReal_mul h0,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => add_nonneg h1 (waste_nn x))] at ht
  simp_rw [ENNReal.ofReal_add h1 (waste_nn _)] at ht
  rw [mean_eq ha hb,share,mul_assoc,mul_assoc,← mul_add]
  exact mul_le_mul_right ht _

end Bulk.Glow
