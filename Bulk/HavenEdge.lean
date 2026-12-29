module

public import Bulk.HavenNet

/-! # Small pair-energy integrals give a positive expansion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Haven
open MeasureTheory Finset Activity Classical
open scoped ENNReal
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {M : Net ι Ω} {q D ε : ℝ} {i j : ι}
open BoseGas2D.Gas BoseGas2D.Gas.Expansion
variable (E : Energy Ω) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (G : SimpleGraph ι)

lemma lower_integral {f : Ω → ℝ} (hn : ∀ x, 0 ≤ f x) (ν : Measure Ω) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  by_cases h : Integrable f ν
  · exact (ofReal_integral_eq_lintegral_ofReal h (.of_forall hn)).le
  rw [integral_undef h,ENNReal.ofReal_zero]
  exact zero_le

def Energy.contact (P Q : Measure Ω) :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (E.f x y) ∂Q ∂P

lemma Energy.strike_bound (h : G.Adj i j) :
    ENNReal.ofReal (∫ x, strike (E.net μ G) i j x ∂μ i) ≤ E.contact (μ i) (μ j) := by
  refine le_trans (lower_integral (fun x => (Haven.strike_bound (E.net μ G) i j x).1) (μ i))
    (lintegral_mono fun x => ?_)
  refine le_trans (lower_integral (fun y =>
    sub_nonneg.mpr ((E.net μ G).wr i x j y).2) (μ j)) (lintegral_mono fun y => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [net,h,if_true]
  linarith [Real.add_one_le_exp (-E.f x y)]

lemma Energy.sparse (hq : 0 < q) (hq' : q ≤ 1/2) (hd : 1 ≤ D)
    (hG : ∀ i, ((G.neighborFinset i).card:ℝ) ≤ D)
    (hp : ∀ i j, G.Adj i j → E.contact (μ i) (μ j) ≤ ENNReal.ofReal (price q D)) :
    Sparse (E.net μ G) q D := by
  refine ⟨hq,hq',hd,E.joint μ G,?_,hG,?_⟩
  · intro i x j h y
    change ¬G.Adj i j at h
    simp [net,h]
  intro i j hij
  exact (ENNReal.ofReal_le_ofReal_iff (price_pos hq (zero_lt_one.trans_le hd)).le).mp
    ((E.strike_bound μ G hij).trans (hp i j hij))

end Bulk.Haven
