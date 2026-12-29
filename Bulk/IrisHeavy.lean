module

public import Bulk.IrisRate

/-! # A tail estimate for each candidate set of discarded cells -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Iris
open MeasureTheory Set Classical Wire Turn Turn.Beacon Survive Glow
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J k K m M b : ℕ} {X : Par} {v : Space → ℝ≥0∞}
    {p q α ε η τ μ δ θ c C H r z ρ L T h s D B : ℝ}


variable [NeZero X.N] {hj : 2*(j+1) ≤ J}

def spoiled (X : Par) [NeZero X.N] (ρ c C : ℝ) (hj : 2*(j+1) ≤ J)
    (U : Finset (Cell X.N)) (w : Legs n J) :=
  ∀ x ∈ U, ¬ ready X ρ c C (firsts hj w) (seconds hj w) (ends hj w) x

def heavy (X : Par) [NeZero X.N] (ρ c C δ : ℝ) (hj : 2*(j+1) ≤ J)
    (U : Finset (Cell X.N)) (w : Legs n J) : ℝ≥0∞ :=
  if spoiled X ρ c C hj U w ∧ δ*n ≤ (boxCount X.L X.N U (fun i => w i 0) : ℝ) then 1 else 0

lemma heavy_meas (hv : Measurable X.v) (ρ c C δ : ℝ) (hj : 2*(j+1) ≤ J) (U : Finset (Cell X.N)) :
    Measurable (heavy X ρ c C δ hj U (n:=n)) := by
  have h1 : Measurable fun w : Legs n J => (boxCount X.L X.N U (fun i => w i 0) : ℝ) := by
    unfold boxCount
    refine FlagProbability.measurable_card_filter fun i => ?_
    have hi : Measurable fun w : Legs n J => w i 0 := by fun_prop
    exact hi (Removal.measurableSet_boxOf X.L X.N U)
  have h2 : MeasurableSet {w : Legs n J | spoiled X ρ c C hj U w} := by
    obtain ⟨ha,hb,hc⟩ := parts n hj
    simp only [spoiled,Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      (ready_meas hv ρ c C ha hb hc x).compl
  exact Measurable.ite (h2.inter (measurableSet_le measurable_const h1)) measurable_const measurable_const

lemma heavy_le (h : Fair X ρ T c C θ n hj) (hD : 0 < D) (hd : 0 < δ) (hn : 0 < n)
    (hμ : 0 < ρ*X.s^3) (hn' : ρ*X.s^3*(X.N:ℝ)^3/2 ≤ n) (hs : 8*D ≤ δ*(ρ*X.s^3))
    (hθ : 0 ≤ θ) (ht : θ ≤ rate D δ) (hm : Tail X.v X.L T ρ D X.m n X.N J)
    (U : Finset (Cell X.N)) :
    gridMean X.v X.L T X.m (heavy X ρ c C δ hj U (n:=n)) ≤
      ENNReal.ofReal (4 * Real.exp (-(4*(X.N:ℝ)^3))) := by
  by_cases hu : ρ*X.s^3*U.card ≤ δ*n/D
  · rcases U.eq_empty_or_nonempty with rfl | hU
    · have hz : ¬ δ*(n:ℝ) ≤ 0 := not_le.mpr (by positivity)
      simp [gridMean,heavy,boxCount,hz]
    have h0 := hm U hU (δ*n/D) (by rw [length_side];exact hu)
    rw [mul_div_cancel₀ _ hD.ne'] at h0
    have he : 4*(X.N:ℝ)^3 ≤ δ*n/D := by
      rw [le_div_iff₀ hD]
      linarith only [mul_le_mul_of_nonneg_left hn' hd.le,
        mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (X.N:ℝ)^3)]
    refine le_trans (CountBound.gridMean_mono ?_) (h0.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro w
      unfold heavy
      split
      next h => rw [ite_eq_left h.2]
      · exact bot_le
    · gcongr
  refine le_trans (CountBound.gridMean_mono ?_) ((h U).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro w
    unfold heavy
    split
    next h => unfold spoiled at h; rw [ite_eq_left h.1]
    · exact bot_le
  exact (one_case hD hd hμ hn' (lt_of_not_ge hu) hθ ht).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))

end Bulk.Iris
