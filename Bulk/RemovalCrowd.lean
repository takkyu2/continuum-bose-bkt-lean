module

public import Bulk.MatterCharge
public import Bulk.MatterInsert

public import Bulk.LocalEnough
public import Bulk.LocalIdeal
public import Bulk.LocalCost
public import Bulk.Batch

/-! # Forcing a populated box without a large local field -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Removal

open MeasureTheory Finset Classical
open scoped ENNReal


open Local

variable [ThermalWindow] [Regime]

theorem exists_enough : ∃ H K ρ₁ : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 < ρ₁ ∧
    ∀ ρ T, 0 < ρ → 1 / ρ < ρ₁ → IsLow ρ T →
    ∀ (L : ℝ) (m n k : ℕ) [NeZero k], 1 ≤ L → ∀ gas : Matter ρ m, ρ * L ^ 3 / 4 ≤ n →
      (n : ℝ) ≤ 4 * ρ * L ^ 3 → K ≤ (L / k) ^ 2 * energyScale ρ →
      ∀ ε : ℝ, 0 ≤ ε →
      Real.exp (ε * (energyScale ρ / T * (ρ * (L/k)^3 / 8))) * fieldTrace gas.core L T m n 0 ≤
        fieldTrace gas.core L T m n
          (fun X => 2 * ε * energyScale ρ * (H * (ρ * (L/k)^3)) *
            if ρ * (L/k)^3 / 8 ≤ boxCount L k {0} X then 1 else 0) := by
  have hu := energyUnit_pos
  have hu₁ : 1 ≤ energyUnit := by linarith [energyUnit_ge]
  obtain ⟨H,η,hH,hη,hcost⟩ := Matter.all_cost
  obtain ⟨C,hC,hideal⟩ := ideal_small
  obtain ⟨_,_,rfl,hins⟩ := Matter.insert
  obtain ⟨δ,hδ,hins⟩ := hins 1 one_pos
  refine ⟨H,energyUnit,min η (min δ (min 1 (1/(C*energyUnit)))),hH,hu₁,by positivity,
    fun ρ T hρ hρ₁ hT => ?_⟩
  obtain ⟨hηρ,hρ₁⟩ := lt_min_iff.mp hρ₁
  rw [lt_min_iff,lt_min_iff] at hρ₁
  have hins := hins ρ T hρ hρ₁.1 hT
  have hρ' : 1 ≤ ρ := by simpa using ((div_lt_iff₀ hρ).mp hρ₁.2.1).le
  have hρC := ((one_div_lt_one_div hρ (by positivity : 0 < C * energyUnit)).mp hρ₁.2.2).le
  have hTu : T ≤ energyUnit := by linarith [hT.2.1]
  intro L m n k _ hL hm hn hn' hs ε hε
  have hL₀ := one_pos.trans_le hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hside : 1 ≤ L/k := by nlinarith [div_pos hL₀ hk,side_one hs]
  have hi := hideal hT.1 hTu hL hu₁ hT.2.2 hρC hn'
  have hz := vacuum_bound (hm.rep hρ).measurable hL₀ hT.1 hu hρ hL hn'
    (hins L m n hm hL (by linarith))
  exact enough (hm.rep hρ).measurable hL₀ hT.1 hTu hρ hn hε
    (hcost hL₀ hρ' hηρ hm hside) hi hz

end Bulk.Removal
