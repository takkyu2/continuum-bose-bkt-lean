module

public import Gas.GaugeGrid
import BoseGas2D.Gas.CountBoundMany
import BoseGas2D.Gas.GridUpperPair

/-! # A uniform inverse-density upper power law, including its prefactor -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas

lemma Gauge.enlarge {ρ s C S : ℝ} (hρ1 : 1 ≤ ρ) (hC : 0 < C) (hs : s^2 ≤ S) :
    (4*(C * (ρ*s^2)))^2+256 ≤ ((4*(C*S))^2+256)*ρ^2 := by
  have hρ := one_pos.trans_le hρ1
  have hS := (sq_nonneg s).trans hs
  calc _ ≤ (4*(C * (ρ*S)))^2+256 * ρ^2 := by
          refine add_le_add ?_ (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hρ1))
          gcongr
    _ = _ := by ring

theorem Disk.uniform_grid_upper [ThermalWindow] :
    ∃ ρ₀ C v L₁ : ℝ, 1 ≤ ρ₀ ∧ 0 < C ∧ 0 < v ∧ 0 < L₁ ∧
    ∀ ρ ≥ ρ₀, ∀ T, IsLow ρ T →
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 → ∃ p₀ : ℕ, ∀ p ≥ p₀,
        ∀ x z : Plane, gridOpen (disk ρ) L T m (2 ^ p - 1) n x (x + z) ≤
          ENNReal.ofReal (C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ))) *
            gridPart (disk ρ) L T m (2 ^ p - 1) (n + 1) := by
  obtain ⟨Cm,Km,ξm,hCm,_,hξm,hmany⟩ := CountBound.exists_many_bound
  obtain ⟨Ct,K,ξ,hCt,hK1,hKmin,hξ,htilt⟩ := uniform_tilt (max Km energyUnit)
  let a := min 1 (1/Ct)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha2 : a ≤ 1/Ct := min_le_right _ _
  let S := 4*K
  let D := (4*(Cm*S))^2 + 256
  have hD : 0 < D := by unfold D; positivity
  have hK := one_pos.trans_le hK1
  have hS : 0 < S := by unfold S; positivity
  have hu := energyUnit_ge
  refine ⟨max energyUnit (2/min ξ ξm),(16*D+32)*Real.exp 2*(1+2*S),a/120,max 1 (2 / √(energyUnit/K)),
    le_max_of_le_left (by linarith),by positivity,by positivity,lt_max_of_lt_left one_pos,fun ρ hρ₀ T ht => ?_⟩
  obtain ⟨hρu,hρξ⟩ := max_le_iff.mp hρ₀
  have hρ : 0 < ρ := energyUnit_pos.trans_le hρu
  have hTu : T ≤ energyUnit := by linarith [ht.1,ht.2]
  have hT := ht.1
  have hξρ : 1/ρ < min ξ ξm := by
    rw [div_lt_iff₀ hρ]
    linarith [(div_le_iff₀ (by positivity : 0 < min ξ ξm)).mp hρξ]
  have hprice := htilt ρ T hρ (lt_min_iff.mp hξρ).1 ht
  have hM := hmany ρ T hρ (lt_min_iff.mp hξρ).2 ht
  have hla : a*T/ρ ≤ 1 := by
    rw [div_le_iff₀ hρ,one_mul]
    exact (mul_le_of_le_one_left hT.le ha1).trans (hTu.trans hρu)
  have hla2 : a*T/ρ * (Ct * (ρ/T)) ≤ 1 := by
    rw [show a*T/ρ * (Ct * (ρ/T)) = a*Ct by field_simp]
    exact (le_div_iff₀ hCt).mp ha2
  rw [show a/120*T/ρ = a*T/ρ/120 by ring]
  intro L m n hL hm hn
  obtain ⟨h₁,h₃⟩ := max_le_iff.mp hL
  have hL0 := one_pos.trans_le h₁
  have hn' : ((n+1:ℕ):ℝ) ≤ 4 * ρ * L^2 := by
    push_cast
    linarith [show 0 ≤ ρ * L^2 by positivity]
  obtain ⟨k,hk,hkl,hkr⟩ := GridUpper.exists_boxes hK energyUnit_pos h₃
  haveI : NeZero k := ⟨hk.ne'⟩
  have hs1 : 1 ≤ (L/k)^2 := side_one (((max_le_iff.mp hKmin).2).trans hkl)
  have hs2 : (L/k)^2 ≤ S := by
    unfold S
    linarith [side_small (sq_nonneg _) hkr]
  have hs : L/k ≤ S := by nlinarith [show 0 < L/k by positivity]
  refine Gauge.all_pairs hL0 hT energyUnit_pos.le hs hs1 hρ hD (by positivity) hla hCt hla2
    hprice h₁ hkl hkr hm hn' ?_
  refine eventually_all.2 fun c => ?_
  obtain ⟨p₀,hp⟩ := hM L m (n+1) k {c} h₁ hm hn' hk (((max_le_iff.mp hKmin).1).trans hkl)
    (Finset.singleton_nonempty _)
  filter_upwards [eventually_ge_atTop p₀] with p hge
  refine (hp (p+1) (by omega)).2.trans ?_
  simp only [Finset.card_singleton,Nat.cast_one,mul_one]
  exact ENNReal.ofReal_le_ofReal (Gauge.enlarge (by linarith) hCm hs2)

end BoseGas2D.Gas
