module

public import Bulk.PackingUnits

/-! # A strictly positive admissible proportion of the particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Packing

open MeasureTheory Set Classical Metric
open scoped ENNReal
open Unfold
variable {ι : Type} {v : Space → ℝ≥0∞} {L s h r t u ζ B ρ : ℝ} {m n j : ℕ} {a z x : Space}

open Activity
variable {κ q A C M δ H Q d ξ Y R ε τ : ℝ}

structure Plan (B H Q κ δ q d r ξ ε : ℝ) : Prop where
  qpos : 0 < q
  qle : q ≤ 1/2
  height : 0 < H
  kpos : 0 < κ
  dist : 0 < d
  radius : 0 < r
  rle : r ≤ 1
  mark : 0 < ξ
  mle : ξ ≤ 1
  small : 0 < ε
  rare : ε * (2*boost B*factor*d^2/κ) ≤ Activity.rare q (H*d^2)
  fast : (H*d^2)*(ε * (2*boost B*factor*d^2/κ)) ≤ allowance q/4
  local_cost : 16*r^2*Q/κ ≤ allowance q/4
  singular_cost : 32*Q/d ≤ allowance q/4
  bulk_cost : δ*ξ*Q/r^3 ≤ allowance q/4

lemma plan (B : ℝ) (hH : 0 < H) (hQ : 0 < Q) (hκ : 0 < κ)
    (hδ : 0 < δ) (hq : 0 < q) (hq1 : q ≤ 1/2) :
    ∃ d r ξ ε, Plan B H Q κ δ q d r ξ ε := by
  let e := allowance q/4
  have he : 0 < e := div_pos (allowance_pos hq) (by norm_num)
  let d := 32*Q/e
  have hd : 0 < d := by unfold d;positivity
  let r := min 1 (√(e*κ/(16*Q)))
  have hr : 0 < r := by unfold r;positivity
  let ξ := min 1 (e*r^3/(δ*Q))
  have hξ : 0 < ξ := by unfold ξ;positivity
  let J := 2*boost B*factor*d^2/κ
  have hJ : 0 < J := by have := boost_pos B;have := factor_pos;unfold J;positivity
  let ε := min (Activity.rare q (H*d^2)) (e/(H*d^2)) / J
  have hrq := rare_pos hq (show 0 < H*d^2 by positivity)
  have hε : 0 < ε := by unfold ε;positivity
  refine ⟨d,r,ξ,ε,hq,hq1,hH,hκ,hd,hr,min_le_left _ _,hξ,min_le_left _ _,hε,?_,?_,?_,?_,?_⟩
  · exact (div_mul_cancel₀ _ hJ.ne').le.trans (min_le_left _ _)
  · change H*d^2*(ε*J) ≤ e
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact (div_mul_cancel₀ _ hJ.ne').le.trans (min_le_right _ _)
  · have hl : r^2 ≤ e*κ/(16*Q) := by
      exact (pow_le_pow_left₀ hr.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [le_div_iff₀ (by positivity)] at hl
    change _ ≤ e
    rw [div_le_iff₀ hκ]
    linarith
  · change 32*Q/(32*Q/e) ≤ e
    exact le_of_eq (by field_simp)
  · have hl : ξ ≤ e*r^3/(δ*Q) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hl
    change _ ≤ e
    rw [div_le_iff₀ (by positivity)]
    linarith

lemma Plan.criteria (p : Plan B H Q κ δ q d r ξ ε)
    (hρ : 0 < ρ) (hζ : 0 < ζ) (hz : ζ ≤ ε) (he : ρ*ζ^3=κ) :
    Criteria B (H*ρ^2) ζ ((d/ρ)^2) r (Q/ρ) (ξ*ρ) δ q := by
  have hd := p.dist
  have hh := p.height
  have hk := p.kpos
  have h1 := boost_pos B
  have h2 := factor_pos
  have ht := (toll_scale B hd hρ hζ he p.mle).trans
    (mul_le_mul_of_nonneg_right hz (by positivity))
  refine ⟨p.qpos,p.qle,?_,?_⟩
  · rw [show H*ρ^2*(d/ρ)^2 = H*d^2 by field_simp]
    exact ht.trans p.rare
  · rw [price_scale B hd hρ hζ he]
    have h3 := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ H*d^2)).trans p.fast
    linarith only [h3,p.local_cost,p.singular_cost,p.bulk_cost]

end Bulk.Packing
