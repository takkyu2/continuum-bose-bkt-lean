-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for three spatial dimensions and even nonradial interactions on Lean 4.36.0.
module

public import Bulk.Travel

/-!
# The prediction loss of the transport when the positions are known without names
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bulk.Choice

open Bulk.Cubic Phase

theorem IsLocal.loss_le {N M : ℕ} [NeZero N] (obs : Test M) {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true)
    {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w) (q : (Vertex N → ℤ) → ℝ) :
    (∑ c, w c) * ENNReal.ofReal (obs.budget m) ≤ ∑ c, w c * ENNReal.ofReal
      (obs.pay (obs.signal (current m₀ c) - q (divergence (current m₀ c)))) := by
  have hT : (Fintype.card (Coins N M) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right card_coins_ne_zero hT, ← sum_glue m, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [hw.glue, ← Finset.mul_sum]
  rw [mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => obs.nonneg _, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((obs.valid m fun d =>
    q (d + divergence (restCurrent m₀ m c)) - obs.signal (restCurrent m₀ m c)).trans
      (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)))
  rw [current_glue hm, divergence_add, obs.signal_add]
  unfold Test.signal Test.marked
  congr 1
  ring


theorem sum_by_sector {A : Type*} [AddCommMonoid A] {N M : ℕ} [NeZero N] (m : Mask N)
    (F : Coins N M → A) :
    ∑ l, F l = ∑ d ∈ Finset.univ.image fun l : Coins N M => divergence (current m l),
      ∑ l : Coins N M with divergence (current m l) = d, F l :=
  (Finset.sum_fiberwise_of_maps_to (fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)) F).symm

namespace IsPiece

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N M : ℕ} {m₀ : Mask N} [NeZero N] {K : ℕ}
  {s r₀ τ η : ℝ} {P : Vertex N → Set Space} {h f : ι → Space → ℝ≥0∞}
  {a : ι → Fin 3 → ℤ} {κ : Kept m₀ M ↪ ι} (H : IsPiece K s r₀ τ η P h f a κ)

include H

/-- Choices with the same divergence differ by new names and lifts. -/
theorem exists_relabel_coins {c c' : Coins N M}
    (hc : divergence (current m₀ c') = divergence (current m₀ c)) :
    ∃ (σ : Equiv.Perm ι) (u : ι → Fin 3 → ℤ),
      (∀ y, coinDensity s r₀ P f a κ c' (fun i => y (σ i) + period (N * s) (u i)) =
        coinDensity s r₀ P f a κ c y) ∧
      ∀ (obs : Test M) (y : ι → Space), coinDensity s r₀ P f a κ c y ≠ 0 →
        obs.score N s (N * s) a (fun i => y (σ i) + period (N * s) (u i)) =
          obs.score N s (N * s) a y +
            (obs.signal (current m₀ c') - obs.signal (current m₀ c)) := by
  obtain ⟨π, hπ⟩ := exists_perm_of_divergence_eq hc
  obtain ⟨σ, u, h1, -, hrest, h2⟩ := exists_relabel (s := s) (P := P) (κ := κ) (f := f) (place κ a c)
    (place κ a c') π fun k => by rw [H.boxClass_place, H.boxClass_place, hπ]
  refine ⟨σ, u, fun y => h1 _ r₀ rfl y, fun obs y hy => ?_⟩
  have hy' : coinDensity s r₀ P f a κ c' (fun i => y (σ i) + period (N * s) (u i)) ≠ 0 := by
    exact (show coinDensity s r₀ P f a κ c' _ = _ from h1 _ r₀ rfl y).trans_ne hy
  have hr := H.route_change obs hy hy' fun i hi => by
    rw [(hrest i hi).1, (hrest i hi).2, LoopBounds.period_zero, add_zero]
  have hf : ∑ i, obs.coord (y (σ i) + period (N * s) (u i)) / (N * s) =
      ∑ i, obs.coord (y i) / (N * s) + (flux obs.z (current m₀ c') - flux obs.z (current m₀ c)) := by
    have hs := H.side.ne'
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have he : ∑ i, obs.coord (y (σ i) + period (N*s) (u i)) = ∑ i, obs.coord (y i) +
        s * ∑ k, (point obs.z (place κ a c' k) - point obs.z (place κ a c k)) := by
      simp only [Test.coord, point, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, h2 y]
      ring
    rw [← Finset.sum_div, he, flux_eq, flux_eq, ← Finset.sum_sub_distrib, add_div,
      Finset.sum_div]
    congr 1
    rw [mul_comm (N : ℝ) s, mul_div_mul_left _ _ hs, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [point, place, Pi.add_apply, Int.cast_add]
    ring
  simp only [Test.score, Test.signal, hf]
  linarith only [hr]

theorem coinMass_congr {c c' : Coins N M}
    (hc : divergence (current m₀ c') = divergence (current m₀ c)) :
    coinMass s r₀ P f a κ c' = coinMass s r₀ P f a κ c := by
  obtain ⟨σ, u, h1, -⟩ := H.exists_relabel_coins hc
  unfold coinMass
  rw [← (measurePreserving_relabel σ fun i => period (N * s) (u i)).lintegral_comp
    (H.measurable_coinDensity c')]
  exact lintegral_congr h1

/-- The prediction loss of the transport for one density with coins. -/
theorem sum_variance_le (obs : Test M) {g : (ι → Space) → ℝ} (hg : Measurable g)
    (hgp : ∀ y (σ : Equiv.Perm ι) (u : ι → Fin 3 → ℤ),
      g (fun i => y (σ i) + period (N * s) (u i)) = g y) :
    ∃ q : (Vertex N → ℤ) → ℝ, ∑ c, coinMass s r₀ P f a κ c * ENNReal.ofReal
        (obs.pay (obs.signal (current m₀ c) - q (divergence (current m₀ c)))) ≤
      ∑ c, ∫⁻ y, coinDensity s r₀ P f a κ c y *
        ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y)) := by
  classical
  choose center hcenter using fun d : Vertex N → ℤ =>
    obs.minimum (Finset.univ.filter fun l : Coins N M => divergence (current m₀ l) = d)
      (fun l => obs.signal (current m₀ l))
  refine ⟨center, ?_⟩
  rw [sum_by_sector m₀, sum_by_sector m₀]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨c₀, -, hc₀⟩ := Finset.mem_image.1 hd
  set A := Finset.univ.filter fun l : Coins N M => divergence (current m₀ l) = d with hA
  set Hm := center d with hHm
  have hT : Measurable fun y : ι → Space => obs.score N s (N * s) a y := obs.measurable_score _ _ _
  have h1 : ∀ c ∈ A, ∫⁻ y, coinDensity s r₀ P f a κ c y *
      ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y)) =
      ∫⁻ y, coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal (obs.pay (obs.signal (current m₀ c) -
        (obs.signal (current m₀ c₀) - obs.score N s (N * s) a y + g y))) := fun c hc => by
    have hc' : divergence (current m₀ c) = divergence (current m₀ c₀) := by
      rw [hc₀]; exact (Finset.mem_filter.1 hc).2
    obtain ⟨σ, u, h1, h2⟩ := H.exists_relabel_coins hc'
    have hm : Measurable fun y => coinDensity s r₀ P f a κ c y *
        ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y)) :=
      (H.measurable_coinDensity c).mul (obs.meas.comp (hT.sub hg)).ennreal_ofReal
    rw [← (measurePreserving_relabel σ fun i => period (N * s) (u i)).lintegral_comp hm]
    refine lintegral_congr fun y => ?_
    rw [h1, hgp]
    by_cases hy : coinDensity s r₀ P f a κ c₀ y = 0
    · rw [hy,zero_mul,zero_mul]
    rw [h2 obs y hy]
    congr 3
    ring
  have h2 : ∀ c ∈ A, coinMass s r₀ P f a κ c = coinMass s r₀ P f a κ c₀ := fun c hc =>
    H.coinMass_congr (by rw [hc₀]; exact (Finset.mem_filter.1 hc).2)
  have hD := H.measurable_coinDensity c₀
  calc ∑ c ∈ A, coinMass s r₀ P f a κ c * ENNReal.ofReal
        (obs.pay (obs.signal (current m₀ c) - center (divergence (current m₀ c))))
      = ∑ c ∈ A, coinMass s r₀ P f a κ c₀ * ENNReal.ofReal
          (obs.pay (obs.signal (current m₀ c) - Hm)) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [h2 c hc, (Finset.mem_filter.1 hc).2]
    _ = ∫⁻ y, coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal
          (∑ c ∈ A, obs.pay (obs.signal (current m₀ c) - Hm)) := by
        rw [lintegral_mul_const _ hD, ENNReal.ofReal_sum_of_nonneg fun _ _ => obs.nonneg _,
          Finset.mul_sum]
        rfl
    _ ≤ ∫⁻ y, ∑ c ∈ A, coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal
          (obs.pay (obs.signal (current m₀ c) - (obs.signal (current m₀ c₀) -
            obs.score N s (N * s) a y + g y))) := by
        refine lintegral_mono fun y => ?_
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => obs.nonneg _]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hcenter d _)) _
    _ = ∑ c ∈ A, ∫⁻ y, coinDensity s r₀ P f a κ c y *
          ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y)) := by
        have hm : ∀ c ∈ A, Measurable fun y => coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal
            (obs.pay (obs.signal (current m₀ c) - (obs.signal (current m₀ c₀) -
              obs.score N s (N * s) a y + g y))) := fun c _ =>
          hD.mul (obs.meas.comp (measurable_const.sub ((measurable_const.sub hT).add hg))).ennreal_ofReal
        rw [lintegral_finsetSum _ hm]
        exact Finset.sum_congr rfl fun c hc => (h1 c hc).symm

/-- **The prediction loss on a piece.** -/
theorem sum_condVariance_le (obs : Test M) {g : (ι → Space) → ℝ} (hg : Measurable g)
    (hgp : ∀ y (σ : Equiv.Perm ι) (u : ι → Fin 3 → ℤ),
      g (fun i => y (σ i) + period (N * s) (u i)) = g y) :
    ∑ X, (∑ c, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (8 * M)) (place κ a c) X) *
        ENNReal.ofReal (obs.budget (maskOf m₀ X)) ≤
      ∫⁻ y, (∑ c, coinDensity s r₀ P f a κ c y) *
        ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y)) := by
  obtain ⟨q, hq⟩ := H.sum_variance_le obs hg hgp
  have hT : Measurable fun y : ι → Space => obs.score N s (N * s) a y := obs.measurable_score _ _ _
  have h1 : ∀ e X, m₀ e = true → maskOf m₀ X e = true := fun e X he => maskOf_eq_true.2 (.inl he)
  calc _ ≤ ∑ X, ∑ c, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (8 * M)) (place κ a c) X *
          ENNReal.ofReal (obs.pay (obs.signal (current m₀ c) - q (divergence (current m₀ c)))) :=
        Finset.sum_le_sum fun X _ => (H.isLocal_exceptional X).loss_le obs (fun e => h1 e X) q
    _ = ∑ c, coinMass s r₀ P f a κ c * ENNReal.ofReal
          (obs.pay (obs.signal (current m₀ c) - q (divergence (current m₀ c)))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_mul, H.sum_exceptional]
    _ ≤ _ := hq
    _ = _ := by
        have hm : ∀ c ∈ (Finset.univ : Finset (Coins N M)), Measurable fun y =>
            coinDensity s r₀ P f a κ c y * ENNReal.ofReal (obs.pay (obs.score N s (N * s) a y - g y)) :=
          fun c _ => (H.measurable_coinDensity c).mul (obs.meas.comp (hT.sub hg)).ennreal_ofReal
        rw [← lintegral_finsetSum _ hm]
        exact lintegral_congr fun y => (Finset.sum_mul _ _ _).symm

end IsPiece

end Bulk.Choice
