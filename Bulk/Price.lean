module

public import Bulk.LocalCapacity
public import Bulk.LocalRequirement
public import Bulk.Continuum
import Bulk.FieldBoundTools

/-! # Local energy bounds

The first estimates give a direct pointwise bound for flat cores.
The general argument in `exists_scale` only needs positive measure of the active part of
a single short ball. It spends part of the kinetic energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Bulk

variable [Profile]

namespace Soft

variable (hc : ∀ z, ‖z‖ ≤ 9/10 → Profile.shape z = 1)

variable {ρ H L : ℝ} {k m n s : ℕ} [NeZero k]

include hc in
theorem point_price (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 64 ≤ H * ρ) (hL : 0 < L)
    (ha : 1 ≤ L / k) (hs : H * ρ * (L / k) ^ 3 ≤ s ^ 2) (hm : 1 ≤ m)
    (B : Finset (Fin 3 → ZMod k)) (X : Fin n → Space) (hX : X ∈ cells (Fin n) L)
    (hb : ∀ i, boxOf L k (X i) ∈ B) :
    H * (1 / 256) * (n - B.card * s ^ 2 : ℝ) ≤ 2⁻¹ * energy (softCore ρ) L m X := by
  have hρ0 : 0 < ρ := by linarith
  let P := fun i j => if i = j then (0 : ℝ) else
    (min (pairValue (softCore ρ) L (X i - X j)) (m : ℝ≥0∞)).toReal
  let r := H * ρ / 64
  have hr' : 1 ≤ r := by unfold r; linarith
  have hp (i j : Fin n) : 0 ≤ ρ * P i j := by
    unfold P; split <;> positivity
  have he (i j : Fin n) (hij : i ≠ j) (heq : bins L k (X i) = bins L k (X j)) :
      1 ≤ ρ * P i j := by
    unfold P
    rw [if_neg hij]
    have hlo : ENNReal.ofReal (1 / ρ) ≤ pairValue (softCore ρ) L (X i - X j) := by
      rw [pairValue_eq (v := softCore ρ) (fun _ => by rw [softCore,softCore,Profile.even])]
      refine le_trans ?_ (ENNReal.le_tsum (f := fun w => softCore ρ (X i - X j + period L w)) 0)
      have hz : period L 0 = 0 := by ext; simp [period]
      rw [hz,add_zero,softCore,hc _ (diam_bin hL (hX i) (hX j) heq),mul_one]
    have hm' : ENNReal.ofReal (1 / ρ) ≤ (m : ℝ≥0∞) :=
      le_trans (ENNReal.ofReal_le_one.mpr (by rw [div_le_iff₀ hρ0]; simpa)) (by exact_mod_cast hm)
    have he := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _)) (le_min hlo hm')
    rw [ENNReal.toReal_ofReal (by positivity)] at he
    exact (mul_one_div_cancel hρ0.ne').ge.trans (mul_le_mul_of_nonneg_left he hρ0.le)
  have hc := pay_fibers (refinement L B) (fun i => bins L k (X i))
    (fun i => mem_refinement hL (hX i) (hb i)) hp he hr'
  simp_rw [← Finset.mul_sum] at hc
  have hcap : ((refinement L B).card : ℝ) * r ≤ B.card * (s : ℝ) ^ 2 := by
    calc
      _ ≤ B.card * (27 * (L / k) ^ 3) * r :=
        mul_le_mul_of_nonneg_right (refinement_size ha B) (by linarith)
      _ = B.card * (27 / 64 * (H * ρ * (L / k) ^ 3)) := by unfold r; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact le_trans (mul_le_of_le_one_left (by positivity) (by norm_num)) hs
  have hu := (mul_le_mul_of_nonneg_left (sub_le_sub_left hcap (n : ℝ)) (by linarith : 0 ≤ r)).trans hc
  change H * (1 / 256) * (n - B.card * s ^ 2 : ℝ) ≤ 2⁻¹ * (2⁻¹ * ∑ i, ∑ j, P i j)
  apply (mul_le_mul_iff_right₀ hρ0).mp
  unfold r at hu
  linarith

open FieldBound in
include hc in
theorem form_price (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 64 ≤ H * ρ) (hL : 0 < L)
    (ha : 1 ≤ L / k) (hs : H * ρ * (L / k) ^ 3 ≤ s ^ 2) (hm : 1 ≤ m) :
    BoxCost (softCore ρ) L m k s (H * (1 / 256)) n := by
  intro B D hD f hf
  have hn := isNice_of_isTrial hf
  have hU := Slab.isPotential_energy (n := n) (measurable_core ρ) L m
  obtain ⟨A, hA⟩ := hU.bounded
  have hi := hn.integrableOn_energy hL hU.measurable hA
  unfold formEnergy
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((hn.sq.integrableOn hL).const_mul _) (hi.const_mul _)
    (measurableSet_cells _) fun X hX => ?_
  have hg := gradSq_nonneg f X
  by_cases h : ∀ i, X i ∈ D
  · have h1 := point_price hc hρ hH hr hL ha hs hm B X hX (fun i => hD _ (h i))
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (f X))
    linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [isTrial_eq_zero (i := i) hf hi]
    simp; positivity

include hc in
theorem capacity (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 64 ≤ H * ρ) (hL : 0 < L)
    (h : 1 ≤ (L / k) ^ 2) :
    ∃ s : ℕ, 0 < s ∧ (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 3 ∧
      ∀ m, 1 ≤ m → ∀ n, BoxCost (softCore ρ) L m k s (H * (1 / 256)) n := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 1 ≤ L / k := by
    nlinarith [div_pos hL hk]
  let x := H * ρ * (L / k) ^ 3
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ha)
  have hx0 : 0 < x := one_pos.trans_le hx
  have hx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  let s := ⌈√x⌉₊
  have hs : x ≤ (s : ℝ) ^ 2 := by
    simpa [Real.sq_sqrt hx0.le] using pow_le_pow_left₀ (Real.sqrt_nonneg x) (Nat.le_ceil (√x)) 2
  have hs' : (s : ℝ) ≤ 2 * √x := by
    unfold s
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg x)]
  refine ⟨s, Nat.ceil_pos.mpr (by positivity), ?_, fun m hm n =>
    form_price hc hρ hH hr hL ha hs hm⟩
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hx0.le]
  unfold x; ring

variable [ThermalWindow]

/-- The coefficient can be chosen before H once its required energy is bounded. -/
theorem exists_scale [Local.Access] (D : ℝ) (hD : D ≤ Local.target ThermalWindow.upper) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ H, 0 < H → c * H ≤ D →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ, 0 < ρ → 1 / ρ < δ → ∀ (L : ℝ) (k : ℕ) [NeZero k],
      0 < L → energyUnit ≤ (L / k) ^ 2 * energyScale ρ → ∃ s : ℕ, 0 < s ∧
        (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 3 ∧
          ∀ m, 1 ≤ m → ∀ n, BoxCost (softCore ρ) L m k s (c * H * energyScale ρ) n := by
  obtain ⟨t⟩ := Local.window Profile.measurable Local.Access.supported
  obtain ⟨c,hc₀,hc₁,h⟩ := Local.scale Profile.measurable Profile.even t energyUnit_pos
    (D:=D) (fun q hq => Local.radius_bound _ _ (hq.trans hD))
  refine ⟨c,hc₀,hc₁,fun H hH hH' => ?_⟩
  obtain ⟨δ,hδ,hδ'⟩ := h H hH hH'
  exact ⟨δ,hδ,fun ρ hρ hρ' L k _ hL hside => hδ' ρ hρ hρ' L k hL (side_one hside)⟩

end Soft
end Bulk
