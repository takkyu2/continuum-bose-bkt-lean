module

public import Gas.HighCap
public import Gas.Suppress

/-! # A single box threshold for twists in one principal coordinate -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Phase

open MeasureTheory Finset Planar Sparse Rates Filter
open scoped ENNReal

theorem high_axis [ThermalWindow] :
    ∃ ρ₀ ξ L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < ξ ∧ 0 < L₀ ∧
      ∀ ρ ≥ ρ₀, ∀ T, IsLow ρ T →
        ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
        ∀ z : Plane, |z 0| ≤ 1/2 →
          (twistedZ ρ L T (n+1) z (2*Real.pi)).re ≤
            Real.exp (-(min (Real.log ((n+1:ℝ)^2)) (ξ*(ρ/T)*(z 0)^2))) *
              (partitionFunction (disk ρ) L T (n+1) 0).re := by
  obtain ⟨M,k₀,hM,hk₀,hmasks⟩ := high_mask
  obtain ⟨D,ξ,hD,hξ,h⟩ := scaled_cut hM one_pos
  obtain ⟨L₀,hL₀,hcuts⟩ := h k₀
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp (hmasks.and hcuts)
  let d := max (b₀+1:ℝ) (16 * D^2 / ξ)
  have hd : 1 ≤ d := le_max_of_le_left (by linarith)
  refine ⟨max 1 (4*(d+1)/ξ),ξ/64,L₀,le_max_left _ _,by positivity,hL₀,
    fun ρ hρ₀ T hT L n hl hn hn' z hz => ?_⟩
  obtain ⟨hρ1,hq⟩ := max_le_iff.mp hρ₀
  have hρ := one_pos.trans_le hρ1
  let b := ⌊ξ*ρ/2⌋₊
  have hf : ξ * ρ / 2 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdρ := (div_le_iff₀ hξ).mp hq
  have hb' : ξ * ρ / 4 ≤ (b : ℝ) := by linarith
  have hdb : d ≤ (b:ℝ) := by linarith
  have hb : 1 ≤ b := by exact_mod_cast hd.trans hdb
  have hb₀' : b₀ ≤ b := by
    exact_mod_cast (by linarith [show (b₀:ℝ) + 1 ≤ b from (le_max_left _ _).trans hdb] :
      (b₀:ℝ) ≤ b)
  have hB : (b:ℝ)/ρ < ξ := by
    rw [div_lt_iff₀ hρ]
    have : (b:ℝ) ≤ ξ * ρ / 2 := Nat.floor_le (by positivity)
    linarith
  obtain ⟨hmask,hL⟩ := hb₀ b hb₀'
  refine pass (hL₀.trans_le hl) hT.1 z (by positivity) (fun m hm => ?_)
  obtain ⟨p₀,hp₀⟩ := hL ρ T hρ hB hT L m n hl hm hn hn'
  refine ⟨p₀,fun P hP => ?_⟩
  obtain ⟨k,inst,s,t,j',J,r₀,ν,q₁,K₁,M₁,rfl,hk,hs,hsD,ht,hβ,_,_,htJ,_,hj,w,hw,hrare⟩ :=
    hp₀ P hP
  rw [mul_one] at hβ
  have hk' := hk₀.trans hk
  obtain ⟨hd0,hd1⟩ := residue_ok hb hk'
  have hN : 1 ≤ (n+1:ℝ) := by simp
  have he := residue_cap hD hξ hs hsD hk' hb hb' ((le_max_right _ _).trans hdb) hN hn'
  have hlog := Real.log_nonneg (one_le_pow₀ hN (n:=2))
  have hT0 := hT.1
  refine (grid (Disk.repulsive hρ) hs hT.1 hj ht htJ hd0 hd1
    (by unfold Rates.step;positivity) (hmask k hk) hw hrare z hz).trans ?_
  refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine loss_cap hT0 hβ hz hd0
    (he.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))))
    (le_min hlog (by positivity)) ((min_le_right _ _).trans ?_)
  calc _ = (ξ * ρ / 4) * ((z 0)^2 / (16*T)) := by ring
    _ ≤ (b:ℝ) * ((z 0)^2 / (16*T)) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = _ := by ring

end BoseGas2D.Gas.Phase
