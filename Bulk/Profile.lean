module

public import Bulk.Ratio
public import Bulk.LocalPatch
public import Bulk.LegsBasic
public import Bulk.UnfoldLegs

/-! # High density at fixed range

The profile can have no uniform lower bound on any neighbourhood of zero.
The profile and its range are fixed before the volume is chosen.
-/
@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Bulk

class Profile where
  shape : Space → ℝ≥0∞
  measurable : Measurable shape
  even : ∀ z, shape (-z) = shape z
  small : ∀ z, shape z ≤ 1
  outside : ∀ z, 1 < ‖z‖ → shape z = 0

variable [Profile]

def softCore (ρ : ℝ) (z : Space) := ENNReal.ofReal (1 / ρ) * Profile.shape z

namespace Soft

theorem measurable_core (ρ : ℝ) : Measurable (softCore ρ) :=
  Profile.measurable.const_mul _

theorem core_le (ρ : ℝ) (z : Space) : softCore ρ z ≤ ENNReal.ofReal (1 / ρ) :=
  mul_le_of_le_one_right zero_le (Profile.small z)

theorem range_core (ρ : ℝ) (z : Space) (hz : 1 < ‖z‖) : softCore ρ z = 0 := by
  rw [softCore, Profile.outside z hz,mul_zero]

theorem repulsive {ρ : ℝ} (hρ : 0 < ρ) : IsRepulsive (softCore ρ) :=
  ⟨measurable_core ρ,fun z => by rw [softCore,softCore,Profile.even],
    ⟨1/ρ,by positivity,core_le ρ⟩,⟨1,one_pos,range_core ρ⟩⟩

omit [Profile] in
lemma image_unique {L : ℝ} (hL : 2 < L) {z : Space} {u w : Fin 3 → ℤ}
    (hu : ‖z + period L u‖ ≤ 1) (hw : ‖z + period L w‖ ≤ 1) : u = w := by
  have hs : ‖period L (u - w)‖ ≤ 2 := by
    rw [Unfold.period_sub, ← add_sub_add_left_eq_sub _ _ z]
    exact (norm_sub_le _ _).trans (by linarith)
  funext i
  by_contra hi
  have hp : 1 ≤ |((u i - w i : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have he := (PiLp.norm_apply_le (period L (u - w)) i).trans hs
  simp only [period,Pi.sub_apply,WithLp.ofLp_toLp,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < L by linarith)] at he
  nlinarith

lemma local_bound {L : ℝ} (hL : 2 < L) (ρ : ℝ) (z : Space) :
    pairValue (softCore ρ) L z ≤ ENNReal.ofReal (1 / ρ) := by
  rw [pairValue_eq (v := softCore ρ) (fun _ => by rw [softCore,softCore,Profile.even])]
  by_cases hu : ∃ u, ‖z + period L u‖ ≤ 1
  · obtain ⟨u,hu⟩ := hu
    rw [tsum_eq_single u fun w hw => range_core ρ _ (lt_of_not_ge fun he =>
      hw (image_unique hL he hu))]
    exact core_le ρ _
  · push Not at hu
    simp only [fun u => range_core ρ _ (hu u),tsum_zero,zero_le]

lemma local_exact (hc : ∀ z, ‖z‖ ≤ 9/10 → Profile.shape z = 1) {L : ℝ} (hL : 2 < L) (ρ : ℝ) {z : Space}
    (u : Fin 3 → ℤ) (hu : ‖z + period L u‖ ≤ 9/10) :
    pairValue (softCore ρ) L z = ENNReal.ofReal (1 / ρ) := by
  refine le_antisymm (local_bound hL ρ _) ?_
  rw [pairValue_eq (v := softCore ρ) (fun _ => by rw [softCore,softCore,Profile.even])]
  refine le_trans ?_ (ENNReal.le_tsum (f := fun w => softCore ρ (z + period L w)) u)
  rw [softCore,hc _ hu,mul_one]

theorem trunc {ρ L : ℝ} (hL : 2 < L) (hρ : 1 ≤ ρ) {m : ℕ} (hm : 1 ≤ m) (z : Space) :
    min (pairValue (softCore ρ) L z) (m : ℝ≥0∞) = pairValue (softCore ρ) L z := by
  refine min_eq_left ((local_bound hL _ _).trans ?_)
  have h1 : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast hm
  exact (ENNReal.ofReal_le_one.mpr (one_div_le_one_div_of_le one_pos hρ |>.trans
    (by norm_num))).trans h1

theorem energy_stable {ρ L : ℝ} (hL : 2 < L) (hρ : 1 ≤ ρ) {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    energy (softCore ρ) L m (ι := ι) = energy (softCore ρ) L 1 := by
  funext X
  simp only [energy,trunc hL hρ hm,trunc hL hρ (le_refl 1)]

theorem leg_energy_le {ρ h L : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hL : 2 < L) (m : ℕ)
    {j : ℕ} (w w' : Fin (j + 1) → Space) :
    legEnergy (softCore ρ) L h m w w' ≤ (j + 1 : ℝ) * h / ρ := by
  unfold legEnergy
  have aux (z : Space) : (min (pairValue (softCore ρ) L z) (m : ℝ≥0∞)).toReal ≤ 1 / ρ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ _).trans (local_bound hL ρ z))).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => aux _) hh).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Soft

end Bulk
