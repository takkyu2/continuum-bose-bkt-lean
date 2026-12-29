module

public import Bulk.ScanUnion
public import Bulk.ScanCost
public import Bulk.Counts
public import Bulk.EnvironmentScale
public import Bulk.EnvironmentVisits
public import Bulk.FreePaths
public import Bulk.EnvironmentMean
public import Bulk.Guard

/-! # Rare reserve failures with an explicit separation and arbitrary peak height -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable [ThermalWindow] [Regime]

set_option maxHeartbeats 680000 in
theorem environment_precise (R : ℝ) {ν τ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ) :
    ∃ Kmin : ℝ, ∀ K ≥ Kmin, ∃ c₁ C₂ B ρ₁ A b κ₀ : ℝ, 0 < c₁ ∧ 4*c₁ ≤ τ ∧ 0 < C₂ ∧ 256 * energyUnit ≤ K ∧ 8 * K ≤ B ∧ R * K ≤ B ∧ 0 < ρ₁ ∧ 0 < A ∧ 0 < b ∧ 0 < κ₀ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ q, A * Real.exp (-(b*ρ)) ≤ q →
      ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k], boxLength K ≤ L → ∀ gas : Matter ρ m, ρ * L ^ 3 / 2 ≤ n →
        (n : ℝ) ≤ 2 * ρ * L ^ 3 → IsScale ρ L K B k (1 / T / 2 ^ q₀) →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (ζ : ℝ), 0 < ζ → ζ ≤ 1 → ρ * ζ^3 ≤ κ₀ →
            ∀ (V : Finset (Fin 3 → ZMod k)),
              gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => if ∀ x ∈ V,
                  ¬Plentiful gas.core ρ L (1 / T / 2 ^ p) ζ ν c₁ C₂ m (fun i => firstArm hj (w i))
                    (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
                ENNReal.ofReal (q ^ V.card) := by
  obtain ⟨c', C, α, K₀, hc', hC, hα, hK₀, Hcount⟩ := exists_count_bounds
  let c := min c' τ
  have hc : 0 < c := lt_min hc' hτ
  have hsub : c ≤ c' := min_le_left _ _
  have hloss : 4 * (c/4) ≤ τ := by linarith only [show c ≤ τ from min_le_right _ _]
  let a₀ := c / 200
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  let a := min (min α (a₀/110)) (a₀ / 2 * 256)
  have ha : 0 < a := lt_min (lt_min hα (by positivity)) (by positivity)
  obtain ⟨A,b,hA,hb,hu⟩ := Environment.exists_union_bound (Environment.Kind ⊕ Bool) 200 ha
  obtain ⟨κ, Cv, K₂, g₀, ρv, hκ, hCv, hK₂, hg₀, hρv, Hvis⟩ := Environment.exists_visitors_bound 150 (by positivity : 0 < a₀ / 4)
  obtain ⟨κ₁, C₁, hκ₁, hC₁, Hlong⟩ := exists_isRareTest_long
  obtain ⟨D, hD, hDg, hDκ, hDC⟩ :=
    Environment.exists_long_constant (C₁ := C₁) (C := Cv) (g₀ := g₀) hκ hκ₁ (half_pos ha₀)
  obtain ⟨K₃,g,ρs,hK₃,hg,hρs,Hboxes⟩ := boxes ha₀
  -- the side of the boxes
  refine ⟨max (max K₀ K₂) (max K₃ (256 * energyUnit)), fun K hK => ?_⟩
  have hKK₀ : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKK₂ : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKbig : 256 * energyUnit ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hKK₃ : K₃ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK1 : 1 ≤ K := hK₀.trans hKK₀
  have hK0 : 0 < K := by linarith
  obtain ⟨B₀,κ₀,hB₀,hκ₀,hcheap⟩ := cheap hc hC hν (by positivity : 0 < 1024*K) g
  -- The arm length is fixed before the density and the volume.
  set B : ℝ := max (max (Reserve.armBudget c C K D) (R * K)) (max (8 * K) (max (2 / κ) B₀)) with hB
  have hBB₀ : Reserve.armBudget c C K D ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBR : R * K ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB8 : 8 * K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBκ : 2 / κ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbb : B₀ ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB1 : 1 ≤ B := (Reserve.armBudget_one _ _ _ _).trans hBB₀
  have hB0 : 0 < B := by linarith
  obtain ⟨ρc, hρc, Hcount⟩ := Hcount K hKK₀
  obtain ⟨ρl, hρl, Hlarge⟩ := Environment.exists_large (show 0 < a/256 by positivity)
    (show (0:ℝ)<1/2 by norm_num)
  refine ⟨c / 4, 121 ^ 3 * C, B, min ρv (min ρc (min ρl ρs)), A,b,κ₀, by positivity, hloss,
    by positivity, hKbig, hB8, hBR, by positivity, hA,hb,hκ₀, fun ρ T hρ hρ' hT q hq => ?_⟩
  simp only [lt_min_iff] at hρ'
  obtain ⟨hv', hc', hl',hs'⟩ := hρ'
  obtain ⟨hl8, hlc⟩ := Hlarge ρ hρ hl'
  rw [show a / 256 / 2 * (256 * ρ) = a / 2 * ρ by ring] at hlc
  obtain ⟨q', hq', hq'1, hqr, Hunion⟩ := hu ρ hρ (by linarith) q hq
  have hqcount : 4 * Real.exp (-(α*ρ)) ≤ q' := by
    refine le_trans ?_ hqr
    have h1 : a ≤ α := (min_le_left _ _).trans (min_le_left _ _)
    gcongr
  have hqb : 4 * Real.exp (-(a₀/110 * ρ)) ≤ q' := by
    have h1 : a ≤ a₀/110 := (min_le_left _ _).trans (min_le_right _ _)
    refine le_trans ?_ hqr
    gcongr
  have hla : 2 * Real.exp (-(a₀ / 2 * (256 * ρ))) ≤ q' := by
    refine le_trans ?_ hqr
    rw [← mul_assoc (a₀/2)]
    have h1 : a ≤ a₀ / 2 * 256 := min_le_right _ _
    gcongr
    norm_num
  have hT0 : 0 < T := hT.1
  have Hcount := Hcount ρ T hρ hc' hT q' hqcount
  have Hvis := Hvis ρ T hρ hv' hT
  have Hboxes := Hboxes ρ T hρ hs' hT
  intro L m n k q₀ _ hL gas hn hn' hs
  have hLL₃ := (boxLength_ge K).trans hL
  have hv := gas.rep hρ
  have hL0 : 0 < L := one_pos.trans_le hLL₃
  have hn4 : (n : ℝ) ≤ 4 * ρ * L ^ 3 := by
    have : 0 ≤ ρ * L ^ 3 := by positivity
    linarith
  -- the number of particles in a box
  set μ : ℝ := ρ * (L / k) ^ 3 with hμ
  have hlμ : 256 * ρ ≤ μ := Environment.mean_lower hL0 hρ hKbig hs
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hlμ
  have hδu := Environment.time_mul_energy_le hB0 hB8 hs
  obtain ⟨q₁, hq3, hqq, hqu, hqu'⟩ := Environment.exists_long_time hρ hT hl8 hδu
  have hside : K₂ ≤ (L / k) ^ 2 * energyScale ρ := hKK₂.trans hs.side_lower
  -- the bounds for the single kinds of failure
  obtain ⟨p₁, hp₁⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.2
    fun U : Finset (Fin 3 → ZMod k) => Filter.eventually_atTop.2
      (Hcount L m n k U hL gas hn hn' hs.pos hs.side_lower hs.side_upper))
  have hnumlong := Environment.long_number ha₀ hμ0.le hlμ hDC hla
  obtain ⟨p₃, hp₃⟩ := Hvis L m n k q₁ q₀ (κ₁ * D ^ 2 - C₁) 1 (a₀ * μ) q' hLL₃ gas hn4 hside hq3 hqq hqu
    hqu' hDg zero_le_one hDκ (Environment.mul_time_le hκ hB0 hs zero_le_one (by rwa [mul_one])) hnumlong
  obtain ⟨hs₁,hs₂,hside₂⟩ := lengths hL0 hKbig hs
  obtain ⟨p₄,hp₄⟩ := Hboxes L m n k q₁ q₀ (1024*K) hLL₃ gas hn4 (hKK₃.trans hs.side_lower)
    hq3 hqq hqu hqu' hs₁ hs₂
  refine ⟨max p₁ (max p₃ p₄), fun p hp hqp j' hj' hj ζ hz hz1 hζ => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨hpp₁, hpp₃,hpp₄⟩ := hp
  set h : ℝ := 1 / T / 2 ^ p with hh
  have hh0 : 0 < h := by positivity
  have hjh : ((j' + 1 : ℕ) : ℝ) * h = 1 / T / 2 ^ q₀ := Environment.steps_mul hqp hj'
  have hjh' : ((j' : ℝ) + 1) * h = 1 / T / 2 ^ q₀ := by
    rw [← hjh]
    push_cast
    ring
  have hlongtest : IsRareTest L h (κ₁ * D ^ 2 - C₁)
      {w : Fin (j' + 1 + 1) → Space | IsLong (D * √((j' + 1) * h)) w} := by
    have h1 := Hlong L h D (j' + 1) hL0 hh0 hD.le (by omega)
    rwa [Nat.cast_add_one] at h1
  obtain ⟨ζ₀, _, _, _, _, Hiso⟩ := Soft.guard_for_boxes hv hL0 hT0 m n (2 ^ p - 1) k
    hq' hq'1 zero_lt_one hC hρ hν (by positivity : 0 ≤ a₀ * μ)
  let δ := 1/T/2^q₀
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨harea,hcheap'⟩ := hcheap B ρ (L/k) ζ δ hbb hρ hs₁ hs₂ hz hζ hd hs.time_upper
    gas.core (gas.total hρ)
  have hrate := account_rate hv hL0 hh0 m j' hz (7*(1024*K)) hν
  rw [hjh'] at hrate
  have hfee := hp₄ p hpp₄ hqp
  rw [← hj'] at hfee
  have hm : 0 ≤ limit c C*μ := mul_nonneg (by unfold limit; positivity) hμ0.le
  have hfee' := hfee _ _ _ hm (price_pos hz hν _ (mul_nonneg hd.le
    (show 0 ≤ strength gas.core from ENNReal.toReal_nonneg))) hcheap' (hrate.small hside₂ hd)
  intro V
  have hscale : IsScale ρ L K B k ((j' + 1) * h) := by rwa [hjh']
  refine not_plentiful_le (m := m) (n := n) (k := k) (c := c) (C := C) (a₀ := a₀) (ζ := ζ)
    hv Hunion hL0 hT0 hC.le hρ.le hj hlongtest ?_ ?_ Hiso ?_ _ _ ?_
      (fun _ _ _ _ => plentiful hv (gas.reach hρ) hν hν1 hρ hL0 hh0 m hc hC hD hKbig hBB₀
        hscale hz (hz1.trans hs₁) harea) V
  · intro U a
    refine le_trans ?_ (hp₁ p hpp₁ U a).2
    refine CountBound.gridMean_mono fun w => ?_
    split_ifs with hw hw' hw'
    · exact le_rfl
    · exact absurd (fun x hx => (hw x hx).trans_le (mul_le_mul_of_nonneg_right hsub hμ0.le)) hw'
    all_goals exact zero_le
  · intro U a
    refine le_of_eq_of_le ?_ (hp₁ p hpp₁ U a).1
    congr!
  · exact fun U hU => hp₃ p hpp₃ hqp U hU (j' + 1) hj' _ hlongtest
  · intro U hU t ht
    exact (hfee' U hU t ht).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) hqb _))

set_option maxHeartbeats 680000 in
theorem environment (R : ℝ) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ c₁ C₂ K B ρ₁ A b κ₀ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ 256 * energyUnit ≤ K ∧ 8 * K ≤ B ∧ R * K ≤ B ∧ 0 < ρ₁ ∧ 0 < A ∧ 0 < b ∧ 0 < κ₀ ∧ ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ q, A * Real.exp (-(b*ρ)) ≤ q →
      ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k], boxLength K ≤ L → ∀ gas : Matter ρ m, ρ * L ^ 3 / 2 ≤ n →
        (n : ℝ) ≤ 2 * ρ * L ^ 3 → IsScale ρ L K B k (1 / T / 2 ^ q₀) →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (ζ : ℝ), 0 < ζ → ζ ≤ 1 → ρ * ζ^3 ≤ κ₀ →
            ∀ (V : Finset (Fin 3 → ZMod k)),
              gridMean gas.core L T m (fun w : Legs n (2 ^ p - 1) => if ∀ x ∈ V,
                  ¬IsReserved gas.core ρ L (1 / T / 2 ^ p) ζ ν c₁ C₂ m (fun i => firstArm hj (w i))
                    (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
                ENNReal.ofReal (q ^ V.card) := by
  obtain ⟨K₀,h⟩ := environment_precise R hν hν1 (show (0:ℝ) < 1 by norm_num)
  obtain ⟨c,C,B,ρ₁,A,b,κ,hc,_,hC,hK,hB,hBR,hρ,hA,hb,hκ,H⟩ := h K₀ le_rfl
  refine ⟨c,C,K₀,B,ρ₁,A,b,κ,hc,hC,hK,hB,hBR,hρ,hA,hb,hκ,?_⟩
  intro ρ T h₁ h₂ ht q hq L m n k q₀ hk hl gas hn hn' hs
  obtain ⟨p₀,hp⟩ := H ρ T h₁ h₂ ht q hq L m n k q₀ hl gas hn hn' hs
  refine ⟨p₀, fun p hpp hpq j he hj ζ hz hz' hr V => ?_⟩
  refine le_trans ?_ (hp p hpp hpq j he hj ζ hz hz' hr V)
  exact Environment.gridMean_if_le fun w hw x hx he => hw x hx he.1

end Bulk.Scan
