-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.LocalRequirement
public import Bulk.ArmDefs
import Bulk.Reserve
import Bulk.Counts
public import Bulk.Guard
import Bulk.Visits
import Bulk.FreePaths
import Bulk.Slab
import Bulk.EnvironmentMean
import Bulk.EnvironmentVisits
import Bulk.EnvironmentGood
import Bulk.EnvironmentScale

/-!
# Lemma 7.4

Except on a sparse random set of boxes, every box supplies many strongly good legs, and there are not
too many legs near it.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk

variable [Profile]

variable [ThermalWindow] [Local.Access]

open Classical in
/-- The box `x` supplies at least `c₁ μ` strongly good legs, `μ = ρ s²`, and at most `C₂ μ` legs begin or
end in its neighbourhood. -/
def IsReserved (v : Space → ℝ≥0∞) (ρ L h ζ ν c₁ C₂ : ℝ) (m : ℕ) {k : ℕ} [NeZero k] {n j' : ℕ}
    (P Q : Fin n → Fin (j' + 1) → Space) (b : Fin n → Space) (x : Fin 3 → ZMod k) : Prop :=
  c₁ * (ρ * (L / k) ^ 3) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
      IsStrong v L h m (L / k) ζ ν P Q b i).card ∧
    (Finset.univ.filter fun i => boxOf L k (P i 0) ∈ boxNear 60 {x}).card ≤ C₂ * (ρ * (L / k) ^ 3) ∧
    (Finset.univ.filter fun i => boxOf L k (b i) ∈ boxNear 60 {x}).card ≤ C₂ * (ρ * (L / k) ^ 3)

open Classical in
/-- Good surroundings and a reserve of strongly good legs. -/
private theorem Environment.isReserved_of_good {v : Space → ℝ≥0∞} {ρ L ζ ν c C a₀ D h : ℝ} {m k : ℕ}
    [NeZero k] {n j' : ℕ} {P Q : Fin n → Fin (j' + 1) → Space} {b : Fin n → Space} {x : Fin 3 → ZMod k}
    (hL : 0 < L) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hgood : IsGoodEnvironment ρ L ζ c C a₀ D h P Q b x)
    (hres : c / 4 * (ρ * (L / k) ^ 3) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
      IsStrong v L h m (L / k) ζ ν P Q b i).card) :
    IsReserved v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m P Q b x := by
  have hM : 0 ≤ C * (ρ * (L / k) ^ 3) := by positivity
  have hnum : ((2 * (60 : ℕ) + 1 : ℝ)) ^ 3 = 121 ^ 3 := by norm_num
  refine ⟨hres, ?_, ?_⟩
  · have h1 := Environment.card_near_le (r := 60) (r' := 200) (by norm_num) hM (fun i => P i 0) x
      fun y hy => (hgood.counts _ (by simp) y hy).2.1
    rwa [hnum, ← mul_assoc] at h1
  · have h1 := Environment.card_near_le (r := 60) (r' := 200) (by norm_num) hM b x
      fun y hy => (hgood.counts _ (by simp) y hy).2.1
    rwa [hnum, ← mul_assoc] at h1

open Classical in
/-- The union bound for given bounds of the single kinds of failure. -/
private theorem Environment.not_reserved_le {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {q q' : ℝ}
    (Hunion : ∀ {v : Space → ℝ≥0∞} (_ : IsRepulsive v) {L T : ℝ} (_ : 0 < L) (_ : 0 < T)
      (m n j k : ℕ) [NeZero k] (E : Environment.Kind → (Fin 3 → ZMod k) → Set (Legs n j)),
      (∀ t y, MeasurableSet (E t y)) →
      (∀ t (U : Finset (Fin 3 → ZMod k)), U.Nonempty →
        gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, w ∈ E t y then 1 else 0) ≤
          ENNReal.ofReal (q' ^ U.card)) →
      ∀ (V : Finset (Fin 3 → ZMod k)) (G : Legs n j → Prop),
        (∀ w, G w → ∀ x ∈ V, ∃ t, ∃ y ∈ boxNear 200 {x}, w ∈ E t y) →
        gridMean v L T m (fun w : Legs n j => if G w then 1 else 0) ≤ ENNReal.ofReal (q ^ V.card))
    {ρ L T ζ ν c C a₀ D h g : ℝ} {m k n j j' : ℕ} [NeZero k] (hL : 0 < L) (hT : 0 < T)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hj : 2 * (j' + 1) ≤ j)
    (hlong : IsRareTest L h g {w : Fin (j' + 1 + 1) → Space | IsLong (D * √((j' + 1) * h)) w})
    (h₁ : ∀ (U : Finset (Fin 3 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, (Finset.univ.filter fun i => boxOf L k (w i a) = b).card < c * (ρ * (L / k) ^ 3)
        then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₂ : ∀ (U : Finset (Fin 3 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, C * (ρ * (L / k) ^ 3) < (Finset.univ.filter fun i => boxOf L k (w i a) = b).card
        then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₃ : ∀ (U : Finset (Fin 3 → ZMod k)), U.Nonempty → ∀ (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 3) < (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
        ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ ζ).card
          then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₄ : ∀ (U : Finset (Fin 3 → ZMod k)), U.Nonempty → ∀ (a : ℕ) (ha : a + (j' + 1) ≤ j),
      gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, a₀ * (ρ * (L / k) ^ 3) ≤ Environment.visitors L 150
        {w : Fin (j' + 1 + 1) → Space | IsLong (D * √((j' + 1) * h)) w}
          (fun i => Environment.armAt a ha (w i)) y then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (hres : ∀ (P Q : Fin n → Fin (j' + 1) → Space) (b : Fin n → Space) (x : Fin 3 → ZMod k),
      IsGoodEnvironment ρ L ζ c C a₀ D h P Q b x →
        c / 4 * (ρ * (L / k) ^ 3) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
          IsStrong v L h m (L / k) ζ ν P Q b i).card) (V : Finset (Fin 3 → ZMod k)) :
    gridMean v L T m (fun w : Legs n j => if ∀ x ∈ V,
      ¬IsReserved v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
      ENNReal.ofReal (q ^ V.card) := by
  have hE := Environment.measurableSet_failure (n := n) L (ζ) (c * (ρ * (L / k) ^ 3))
    (C * (ρ * (L / k) ^ 3)) (a₀ * (ρ * (L / k) ^ 3)) (k := k) hj hlong.measurable
  have hU := fun t (U : Finset (Fin 3 → ZMod k)) (hU : U.Nonempty) =>
    Environment.gridMean_failure_le hj (h₁ U) (h₂ U) (h₃ U hU) (h₄ U hU) t
  have hmain := Hunion hv hL hT m n j k _ hE hU V
    (fun w => ∀ x ∈ V, ¬IsReserved v ρ L h ζ ν (c / 4) (121 ^ 3 * C) m (fun i => firstArm hj (w i))
      (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x) (by
      intro w hw x hx
      by_contra! hno
      have hgood := Environment.isGoodEnvironment_of_no_failure hj w x hno
      exact hw x hx (Environment.isReserved_of_good hL hC hρ hgood (hres _ _ _ x hgood)))
  exact le_trans (Environment.gridMean_if_le fun w hw => hw) hmain

open Classical in
/-- **Lemma 7.4.** The probability that all boxes in `V` fail. -/
theorem exists_environment (R : ℝ) :
    ∃ c₁ C₂ K B ρ₁ A b : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ 256 * energyUnit ≤ K ∧ 8 * K ≤ B ∧ R * K ≤ B ∧ 0 < ρ₁ ∧ 0 < A ∧ 0 < b ∧ ∀ ν, 0 < ν → ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T → ∀ q, A * Real.exp (-(b*ρ)) ≤ q →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k], L₁ ≤ L → 1 ≤ m → ρ * L ^ 3 / 2 ≤ n →
        (n : ℝ) ≤ 2 * ρ * L ^ 3 → IsScale ρ L K B k (1 / T / 2 ^ q₀) →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (R : ℝ), 0 < R → ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ R ∧
            ∀ (V : Finset (Fin 3 → ZMod k)),
              gridMean (softCore ρ) L T m (fun w : Legs n (2 ^ p - 1) => if ∀ x ∈ V,
                  ¬IsReserved (softCore ρ) ρ L (1 / T / 2 ^ p) ζ ν c₁ C₂ m (fun i => firstArm hj (w i))
                    (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
                ENNReal.ofReal (q ^ V.card) := by
  letI : Regime := mild
  obtain ⟨c, C, α, K₀, hc, hC, hα, hK₀, Hcount⟩ := exists_count_bounds
  let a₀ := c / 200
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  let a := min α (a₀ / 2 * 256)
  have ha : 0 < a := lt_min hα (by positivity)
  obtain ⟨A,b,hA,hb,hu⟩ := Environment.exists_union_bound Environment.Kind 200 ha
  obtain ⟨κ, Cv, K₂, g₀, ρv, hκ, hCv, hK₂, hg₀, hρv, Hvis⟩ := Environment.exists_visitors_bound 150 (by positivity : 0 < a₀ / 4)
  obtain ⟨κ₁, C₁, hκ₁, hC₁, Hlong⟩ := exists_isRareTest_long
  obtain ⟨D, hD, hDg, hDκ, hDC⟩ :=
    Environment.exists_long_constant (C₁ := C₁) (C := Cv) (g₀ := g₀) hκ hκ₁ (half_pos ha₀)
  -- the side of the boxes
  set K : ℝ := max (max K₀ K₂) (256 * energyUnit) with hK
  have hKK₀ : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKbig : 256 * energyUnit ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := hK₀.trans hKK₀
  have hK0 : 0 < K := by linarith
  -- The arm length is fixed before the density and the volume.
  set B : ℝ := max (max (Reserve.armBudget c C K D) (R * K)) (max (8 * K) (2 / κ)) with hB
  have hBB₀ : Reserve.armBudget c C K D ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBR : R * K ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB8 : 8 * K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBκ : 2 / κ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : 1 ≤ B := (Reserve.armBudget_one _ _ _ _).trans hBB₀
  have hB0 : 0 < B := by linarith
  obtain ⟨ρc, hρc, Hcount⟩ := Hcount K hKK₀
  obtain ⟨ρl, hρl, Hlarge⟩ := Environment.exists_large (show 0 < a/256 by positivity)
    (show (0:ℝ)<1/2 by norm_num)
  refine ⟨c / 4, 121 ^ 3 * C, K, B, min ρv (min ρc ρl), A,b, by positivity,
    by positivity, hKbig, hB8, hBR, by positivity, hA,hb, fun ν hν ρ T hρ hρ' hT q hq => ?_⟩
  let v := softCore ρ
  have hv : IsRepulsive v := Soft.repulsive hρ
  simp only [lt_min_iff] at hρ'
  obtain ⟨hv', hc', hl'⟩ := hρ'
  obtain ⟨hl8, hlc⟩ := Hlarge ρ hρ hl'
  rw [show a / 256 / 2 * (256 * ρ) = a / 2 * ρ by ring] at hlc
  obtain ⟨q', hq', hq'1, hqr, Hunion⟩ := hu ρ hρ (by linarith) q hq
  have hqcount : 4 * Real.exp (-(α*ρ)) ≤ q' := by
    refine le_trans ?_ hqr
    have h1 : a ≤ α := min_le_left _ _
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
  refine ⟨boxLength K, boxLength_pos K, ?_⟩
  intro L m n k q₀ _ hL hm hn hn' hs
  have hLL₃ := (boxLength_ge K).trans hL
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
      (Hcount L m n k U hL (mildGas ρ hm) hn hn' hs.pos hs.side_lower hs.side_upper))
  have hnumlong := Environment.long_number ha₀ hμ0.le hlμ hDC hla
  obtain ⟨p₃, hp₃⟩ := Hvis L m n k q₁ q₀ (κ₁ * D ^ 2 - C₁) 1 (a₀ * μ) q' hLL₃ (mildGas ρ hm) hn4 hside hq3 hqq hqu
    hqu' hDg zero_le_one hDκ (Environment.mul_time_le hκ hB0 hs zero_le_one (by rwa [mul_one])) hnumlong
  refine ⟨max p₁ p₃, fun p hp hqp j' hj' hj R hR => ?_⟩
  obtain ⟨hpp₁, hpp₃⟩ := max_le_iff.mp hp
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
  obtain ⟨ζ, hζ, hζR, hζs, hζν, Hiso⟩ := Soft.guard_for_boxes hv hL0 hT0 m n (2 ^ p - 1) k
    hq' hq'1 hR hC hρ hν (by positivity : 0 ≤ a₀ * μ)
  refine ⟨ζ, hζ, hζR, fun V => ?_⟩
  have hscale : IsScale ρ L K B k ((j' + 1) * h) := by rwa [hjh']
  refine Environment.not_reserved_le (m := m) (n := n) (k := k) (c := c) (C := C) (a₀ := a₀) (ζ := ζ)
    hv Hunion hL0 hT0 hC.le hρ.le hj hlongtest ?_ ?_ Hiso ?_
      (fun _ _ _ _ => Reserve.card_strong_ge hρ hL0 hh0 m hc hC hD hKbig hBB₀ hscale hζ hζs hζν) V
  · intro U a
    refine le_of_eq_of_le ?_ (hp₁ p hpp₁ U a).2
    congr!
  · intro U a
    refine le_of_eq_of_le ?_ (hp₁ p hpp₁ U a).1
    congr!
  · exact fun U hU => hp₃ p hpp₃ hqp U hU (j' + 1) hj' _ hlongtest

end Bulk
