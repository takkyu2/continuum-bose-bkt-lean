module

public import Gas.Occupancy
public import Gas.Continuum
import BoseGas2D.Gas.FieldBoundTools

/-!
# A form lower bound for the soft disk

There are at most nine times the area many fine bins in each large box.
The density threshold r = Hρ / 64 gives the price H/256 per excess particle,
using just half of the interaction energy.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace BoseGas2D.Gas

/-- A region of B boxes may hold B.card * s² particles before it incurs
the linear energy cost. Here s² is a capacity, not the number of bins. -/
def BoxCost (v : ℝ → ℝ≥0∞) (L : ℝ) (m k s : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  ∀ (B : Finset (Fin 2 → ZMod k)) (D : Set Plane), (∀ x ∈ D, boxOf L k x ∈ B) →
    ∀ f : (Fin n → Plane) → ℝ, IsTrial L (fun _ => D) f →
      c * (n - B.card * s ^ 2 : ℝ) * (∫ X in cells (Fin n) L, f X ^ 2) ≤
        2⁻¹ * formEnergy L (energy v L m) f

namespace Disk

variable {ρ H L : ℝ} {k m n s : ℕ} [NeZero k]

theorem point_price (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 64 ≤ H * ρ) (hL : 0 < L)
    (ha : 1 ≤ L / k) (hs : H * ρ * (L / k) ^ 2 ≤ s ^ 2) (hm : 1 ≤ m)
    (B : Finset (Fin 2 → ZMod k)) (X : Fin n → Plane) (hX : X ∈ cells (Fin n) L)
    (hb : ∀ i, boxOf L k (X i) ∈ B) :
    H * (1 / 256) * (n - B.card * s ^ 2 : ℝ) ≤ 2⁻¹ * energy (disk ρ) L m X := by
  have hρ0 : 0 < ρ := by linarith
  let P := fun i j => if i = j then (0 : ℝ) else
    (min (disk ρ (torusNorm L (X i - X j))) (m : ℝ≥0∞)).toReal
  let r := H * ρ / 64
  have hr' : 1 ≤ r := by unfold r; linarith
  have hp (i j : Fin n) : 0 ≤ ρ * P i j := by
    unfold P; split <;> positivity
  have he (i j : Fin n) (hij : i ≠ j) (heq : bins L k (X i) = bins L k (X j)) :
      1 ≤ ρ * P i j := by
    unfold P
    rw [if_neg hij, trunc hρ hm, disk,
      if_pos (diam_bin hL (hX i) (hX j) heq), ENNReal.toReal_ofReal (by positivity)]
    exact (mul_one_div_cancel hρ0.ne').ge
  have hc := pay_fibers (refinement L B) (fun i => bins L k (X i))
    (fun i => mem_refinement hL (hX i) (hb i)) hp he hr'
  simp_rw [← Finset.mul_sum] at hc
  have hcap : ((refinement L B).card : ℝ) * r ≤ B.card * (s : ℝ) ^ 2 := by
    calc
      _ ≤ B.card * (9 * (L / k) ^ 2) * r :=
        mul_le_mul_of_nonneg_right (refinement_size ha B) (by linarith)
      _ = B.card * (9 / 64 * (H * ρ * (L / k) ^ 2)) := by unfold r; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact le_trans (mul_le_of_le_one_left (by positivity) (by norm_num)) hs
  have hu := (mul_le_mul_of_nonneg_left (sub_le_sub_left hcap (n : ℝ)) (by linarith : 0 ≤ r)).trans hc
  change H * (1 / 256) * (n - B.card * s ^ 2 : ℝ) ≤ 2⁻¹ * (2⁻¹ * ∑ i, ∑ j, P i j)
  apply (mul_le_mul_iff_right₀ hρ0).mp
  unfold r at hu
  linarith

open FieldBound in
theorem form_price (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 64 ≤ H * ρ) (hL : 0 < L)
    (ha : 1 ≤ L / k) (hs : H * ρ * (L / k) ^ 2 ≤ s ^ 2) (hm : 1 ≤ m) :
    BoxCost (disk ρ) L m k s (H * (1 / 256)) n := by
  intro B D hD f hf
  have hn := isNice_of_isTrial hf
  have hU := Slab.isPotential_energy (n := n) (measurable_disk ρ) L m
  obtain ⟨A, hA⟩ := hU.bounded
  have hi := hn.integrableOn_energy hL hU.measurable hA
  unfold formEnergy
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((hn.sq.integrableOn hL).const_mul _) (hi.const_mul _)
    (measurableSet_cells _) fun X hX => ?_
  have hg := gradSq_nonneg f X
  by_cases h : ∀ i, X i ∈ D
  · have h1 := point_price hρ hH hr hL ha hs hm B X hX (fun i => hD _ (h i))
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (f X))
    linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [isTrial_eq_zero (i := i) hf hi]
    simp; positivity

theorem capacity (hρ : 1 ≤ ρ) (hH : 0 < H) (hr : 64 ≤ H * ρ) (hL : 0 < L)
    (h : 1 ≤ (L / k) ^ 2) :
    ∃ s : ℕ, 0 < s ∧ (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 2 ∧
      ∀ m, 1 ≤ m → ∀ n, BoxCost (disk ρ) L m k s (H * (1 / 256)) n := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 1 ≤ L / k := by
    nlinarith [div_pos hL hk]
  let x := H * ρ * (L / k) ^ 2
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
    form_price hρ hH hr hL ha hs hm⟩
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hx0.le]
  unfold x; ring

variable [ThermalWindow]

/-- The ratio of the local price scale to the auxiliary energy. -/
def localPrice : ℝ := 1 / (256 * energyUnit)

theorem localPrice_pos : 0 < localPrice := by have := energyUnit_pos; unfold localPrice; positivity

theorem exists_scale (H : ℝ) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ, 0 < ρ → 1 / ρ < δ → ∀ (L : ℝ) (k : ℕ) [NeZero k],
      0 < L → energyUnit ≤ (L / k) ^ 2 * energyScale ρ → ∃ s : ℕ, 0 < s ∧
        (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 2 ∧
          ∀ m, 1 ≤ m → ∀ n, BoxCost (disk ρ) L m k s (localPrice * H * energyScale ρ) n := by
  refine ⟨min 1 (H / 64), by positivity, fun ρ hρ hδ L k _ hL h => ?_⟩
  have hunit := energyUnit_pos
  rw [show localPrice * H * energyScale ρ = H * (1 / 256) by
    unfold localPrice energyScale; field_simp]
  refine capacity ?_ hH ?_ hL (side_one h)
  · have h1 := (div_lt_iff₀ hρ).mp (lt_min_iff.mp hδ).1
    linarith
  · have h1 := (div_lt_iff₀ hρ).mp (lt_min_iff.mp hδ).2
    linarith

end Disk
end BoseGas2D.Gas
