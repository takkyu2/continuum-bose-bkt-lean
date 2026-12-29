-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from Winding. Sparse noise estimates for disjoint annuli, 2026.
module

public import Gas.Annulus
public import BoseGas2D.Planar.Currents

/-! # Detection of a phase line despite random edge erasures -/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace BoseGas2D.Gas.RingTest
open Planar ScaleState Currents

variable {n M : ℕ} [NeZero n] {η σ : ℝ}

def keep (S : Finset (Edge n)) (m : Mask n) : Mask n :=
  fun e => if e ∈ S then m e else true

variable [NeZero M]

theorem local_mask (hν : ErrorLaw (n := n) σ (reportError M)) (S : Finset (Edge n)) (m : Mask n)
    {W : (Edge n → UnitAddCircle) → ℂ} (hw : Measurable W) (hd : DependsOn W (↑S : Set _)) :
    maskMean M (keep S m) W 0 0 = maskMean M m W 0 0 := by
  have := hν.isProb m
  have := hν.isProb (keep S m)
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  congr 1
  unfold errorMeasure
  refine integral_congr_law (S := (↑S : Set (Edge n))) (fun e he => by
    simp [keep,show e ∈ S from he]) ?_ ?_
  · refine (hw.comp ?_).stronglyMeasurable
    refine measurable_pi_iff.mpr fun e => ?_
    exact Measurable.const_add (AddCircle.measurable_mk'.comp (measurable_pi_apply e)) _
  · intro ξ ξ' hξ
    exact hd (fun e he => by simp [observation,hξ e he])

theorem mean_eq (hn : 2 ≤ n) (hν : ErrorLaw (n := n) σ (reportError M)) (η : ℝ) (l : ℕ)
    (z : Vertex n) (m : Mask n) :
    maskMean M (keep (annulus l z) m) (probe (reportError M) η l z m) 0 0 =
      ((∫ ξ, Real.cos (2 * Real.pi * restPhase (reportError M) η l
        (cocurl (cutoff (scale l) 4 5 z)) (ramp l z) m ξ) ∂(errorMeasure (reportError M) m) : ℝ) :
        ℂ) := by
  rw [local_mask (W := probe (reportError M) η l z m) hν _ _ (measurable_phaseTest l _ _ _) (local_probe l z m),
    ← integral_eTurn_eq hν m (measurable_restPhase l _ _ m) (restPhase_neg l _ _ m)]
  have he (θ : Vertex n → UnitAddCircle) :
      (∫ ξ, probe (reportError M) η l z m (observation θ 0 ξ) ∂(errorMeasure (reportError M) m)) =
        ∫ ξ, eTurn ((restPhase (reportError M) η l (cocurl (cutoff (scale l) 4 5 z))
          (ramp l z) m ξ : ℝ) : UnitAddCircle) ∂(errorMeasure (reportError M) m) := by
    refine integral_congr_ae ((hν.ae_generic hn m).mono fun ξ hξ => ?_)
    simp only
    rw [probe,phaseTest_observation l (spread l z) m hξ,rim_pair,rim_pair l z (twistField n 0),
      curl_grad,curl_twistField]
    simp [TurnExp.eTurn_zero]
  have h0 : ∀ θ : Vertex n → UnitAddCircle, char 0 θ = 1 := fun θ => by
    simp [char,TurnExp.eTurn_zero]
  simp only [maskMean,he,h0,one_mul,integral_const,probReal_univ,one_smul]

/-- The estimate is per scale, for every center and every sparse law.
No spatial stationarity of the erasures is used. -/
theorem noise :
    ∃ (M : ℕ) (_ : NeZero M) (p η : ℝ), 0 < p ∧ p < 1 ∧
      ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (l : ℕ) (z : Vertex n),
        HasCost p (fun m => 1 - (maskMean M (keep (annulus l z) m)
          (probe (reportError M) η l z m) 0 0).re) (1/4) := by
  obtain ⟨η,_,hη,ε₀,hε₀,hit⟩ := iteration 14 le_rfl
  obtain ⟨C,hC,hnoise⟩ := noise_hasCost (C₀ := 5) (by norm_num)
  let K := 2 * Real.pi ^ 2 * C + 2 * 26 ^ 2
  have hK : 0 < K := by unfold K; positivity
  let ε := min ε₀ (1/(4*K))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨τ,hτ,hτε,hA⟩ := hit ε hε (min_le_left _ _)
  obtain ⟨M,hM⟩ := exists_nat_gt (1/(τ/2))
  have hm : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
  let : NeZero M := ⟨hm.ne'⟩
  have hs : 3/(4*(M:ℝ)) ≤ (√(τ/2))^2 := by
    have : (0:ℝ) < M := by positivity
    rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM
    linarith
  let p := min (τ/2) (1/2)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨M,inferInstance,p,η,hp,hp1,fun n _ hn l z => ?_⟩
  let ν := reportError (n := n) M
  have hν : ErrorLaw (√(τ/2)) ν := errorLaw_report M hs
  have hsp : (√(τ/2))^2 + p ≤ τ := by
    rw [Real.sq_sqrt (by positivity)]
    linarith [show p ≤ τ/2 from min_le_left _ _]
  have ha := hA n hn _ ν hν p hp.le hsp
  have hr := scale_pos_real l
  have hr1 : (1 : ℝ) ≤ scale l := by exact_mod_cast one_le_scale l
  have h1 := hnoise n hn _ ν hν p η ε hp.le hη hε (hsp.trans hτε) 14 le_rfl l
    (fun i _ x => ha i x) (cocurl (cutoff (scale l) 4 5 z)) z (scale l) hr1
    (fun e => (abs_cocurl_cutoff_le (one_le_scale l) (by norm_num : 4 < 5) z e).trans (by
      push_cast
      rw [show ((5:ℝ) - 4) = 1 by norm_num,one_mul]
      exact div_le_div_of_nonneg_right (by norm_num) hr.le))
    (fun e h => by exact_mod_cast cocurl_cutoff_support (by norm_num : 4 < 5) h)
    (fun i hi => by exact_mod_cast scale_mono hi.le)
  have h2 := charge_hasCost (η := η) hν (a := ε / (scale l : ℝ)^14)
    (by positivity) l (ha l) z (5 * scale l)
  refine ((h1.const_mul (show 0 ≤ 2 * Real.pi ^ 2 by positivity)).add
      (h2.const_mul zero_le_two)).mono (fun m => ?_) ?_
  · rw [mean_eq hn hν,Complex.ofReal_re]
    have h := integral_cos_restPhase_ge (η := η) hν hn l
      (cocurl (cutoff (scale l) 4 5 z)) (ramp l z) m (Q := {x | supDist x z ≤ 5 * scale l})
      (fun x hx => (support hx).2.le)
    simp only [Set.mem_ofPred_eq] at h
    linarith
  · have he : ((5 * scale l : ℕ) : ℝ) / scale l = 5 := by push_cast; field_simp
    rw [he]
    have hKε : K * ε ≤ 1/4 := by
      refine (mul_le_mul_of_nonneg_left (show ε ≤ 1/(4*K) from min_le_right _ _) hK.le).trans_eq ?_
      field_simp
    unfold K at hKε
    linarith only [hKε, div_le_self hε.le (one_le_pow₀ hr1 (n := 14))]

end BoseGas2D.Gas.RingTest
