module

public import Bulk.LocalRequirement
public import Bulk.GridLower
public import Bulk.LimitLower
import Bulk.LayerMean

/-!
# Positive temperature superfluid response for nonradial soft cores

There are k parallel residuals, at least β disjoint time blocks,
and b groups of independent currents with b proportional to ρ.
These three factors give the order ρL/T needed in dimension three.
-/

public section
open scoped ENNReal
namespace Bulk

variable [Profile]

set_option maxHeartbeats 660000 in
theorem Soft.stiffness (Θ : ℝ) (hnr : Local.near Profile.shape Θ) :
    ∃ ρ₀ a : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 2 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        0 < (partitionFunction (softCore ρ) L T (n + 1) 0).re ∧
        a ≤ superfluidFraction (softCore ρ) L T (n + 1) := by
  letI : ThermalWindow := ⟨Θ⟩
  letI : Local.Access := ⟨hnr⟩
  obtain ⟨M,pe,c,k₀,hM,hpe,hpe1,hc,h⟩ := Layers.stiffness_mix
  obtain ⟨D,ξ,hD,hξ,hcuts⟩ := exists_cut hM hpe hpe1 (pow_pos hpe 4) one_pos
  let a := ξ*c/(16*D)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max 1 (4/ξ),a,le_max_left _ _,ha,fun ρ hρ₀ T ht => ?_⟩
  obtain ⟨hρ1,hξρ⟩ := max_le_iff.mp hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hT := ht.1
  have hv := Soft.repulsive hρ
  rw [div_le_iff₀ hξ] at hξρ
  let b : ℕ := ⌊ξ * ρ / 2⌋₊
  have hb' : ξ * ρ / 4 ≤ (b : ℝ) := by
    have hfloor : ξ * ρ / 2 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hb0 : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb'
  have hb : 1 ≤ b := Nat.cast_pos.mp hb0
  have hB : (b : ℝ) / ρ < ξ := by
    rw [div_lt_iff₀ hρ]
    have : (b : ℝ) ≤ ξ * ρ / 2 := Nat.floor_le (by positivity)
    nlinarith
  obtain ⟨L₁,hL₁,H⟩ := hcuts b hb ρ T hρ hB (low_of_le hT ht.2) k₀
  refine ⟨max 3 L₁,lt_max_of_lt_left (by norm_num),fun n L hL hge hle => ?_⟩
  have hL' := (le_max_right _ _).trans hL
  have hL0 := hL₁.trans_le hL'
  have hside : 2 < L := by linarith [(le_max_left _ _).trans hL]
  have hpos := Soft.partition_pos hside hρ1 hL0 hT (n + 1)
  refine ⟨hpos,le_trans ?_ (le_superfluidFraction_of_grid hv hL0 hT (n+1)
    (c := 4*ρ*L*a/T) (by positivity) hpos fun m hm => ?_)⟩
  · push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
  obtain ⟨p₀,hp₀⟩ := H L m n hL' hm hge hle
  refine ⟨p₀,fun p hp => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk0,hs1,hsD,ht,hβ,hJ0,hJD,htJ,hfine,hj,w,he,hrare⟩ :=
    hp₀ p hp
  have hs0 : 0 < s := by linarith
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have h5 := (GridLower.lower_bounds hv hs1 hT hj ht htJ hfine
    (mul_pos hk hc) (by positivity) (b := b) hpe.le (h k hk0) he hrare).1
  refine le_trans (mul_le_mul_left ?_ _) h5
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right hβ (by positivity)))
  unfold a
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsD (show 0 ≤ ξ*ρ by positivity),
    mul_le_mul_of_nonneg_left hb' hD.le]

end Bulk
