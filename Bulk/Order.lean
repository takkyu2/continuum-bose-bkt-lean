module

public import Bulk.LocalRequirement
public import Bulk.GridLower
public import Bulk.LimitLower
import Bulk.RelayMix

/-! # Uniform off-diagonal long-range order at positive temperature -/

public section
open scoped ENNReal

namespace Bulk

variable [Profile]

set_option maxHeartbeats 620000 in
theorem Soft.offDiagonal (Θ : ℝ) (hnr : Local.near Profile.shape Θ) :
    ∃ ρ₀ d : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 2 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L ^ 3 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 3 →
        ∀ x y : Space, (densityMatrix (softCore ρ) L T n x y).im = 0 ∧
          d * ρ ≤ (densityMatrix (softCore ρ) L T n x y).re := by
  letI : ThermalWindow := ⟨Θ⟩
  letI : Local.Access := ⟨hnr⟩
  obtain ⟨M,p,c,g,k₀,hM,hp,hp1,hc,hg,h⟩ := Relay.bulk_mix
  obtain ⟨D,ξ,hD,hξ,hcuts⟩ := exists_cut hM hp hp1 (pow_pos hp 4) one_pos
  refine ⟨max 1 (2/ξ),g/(64*D),le_max_left _ _,by positivity,fun ρ hρ₀ T ht => ?_⟩
  obtain ⟨hρ1,hξρ⟩ := max_le_iff.mp hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hT := ht.1
  have hv := Soft.repulsive hρ
  have hB : ((1:ℕ):ℝ) / ρ < ξ := by
    rw [div_le_iff₀ hξ] at hξρ
    rw [div_lt_iff₀ hρ,Nat.cast_one]
    linarith
  obtain ⟨L₁,hL₁,H⟩ := hcuts 1 le_rfl ρ T hρ hB (low_of_le hT ht.2) k₀
  refine ⟨max 3 L₁,lt_max_of_lt_left (by norm_num),fun n L hL hge hle x y => ?_⟩
  have hL' := (le_max_right _ _).trans hL
  have hL0 := hL₁.trans_le hL'
  have hside : 2 < L := by linarith [(le_max_left _ _).trans hL]
  have hpos := Soft.partition_pos hside hρ1 hL0 hT (n + 1)
  refine le_densityMatrix_of_grid hv hL0 hT n x y (by positivity) hpos fun m hm => ?_
  obtain ⟨p₀,hp₀⟩ := H L m n hL' hm hge hle
  refine ⟨p₀,fun u hu => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk0,hs1,_,ht,hβ,hJ0,hJD,htJ,hfine,hj,w,he,hrare⟩ :=
    hp₀ u hu
  have hs0 : 0 < s := by linarith
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hl := (GridLower.lower_bounds hv hs1 hT hj ht htJ hfine
    (mul_pos hk hc) (by positivity) (b := 1) hp.le (h k hk0) he hrare).2 rfl x (y - x)
  rw [add_sub_cancel] at hl
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) hl
  rw [Nat.cast_one,mul_one] at hJD
  field_simp
  exact hJD

end Bulk
