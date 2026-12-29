module

public import Bulk.DenseDiff
public import Bulk.DenseSize
public import Bulk.Removal
public import Bulk.MatterInsert

/-! # Two-sided cost of changing the particle number -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dense

open MeasureTheory Classical
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ ω H u : ℝ} {m n : ℕ}

variable [ThermalWindow] [Regime]

theorem bounds :
    ∃ a H α ε : ℝ, 0 < a ∧ 0 < H ∧ 0 < α ∧ α ≤ 1/8 ∧ 0 < ε ∧
    ∀ ρ T : ℝ, 0 < ρ → 1/ρ < ε → IsLow ρ T →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (m n i : ℕ) (x : Matter ρ m), L₀ ≤ L →
      ρ*L^3/2 ≤ n → (n:ℝ) ≤ 2*ρ*L^3 → H*ρ ≤ i → (i:ℝ) ≤ α*ρ*L^3 →
      let Z := fun j => fieldTrace x.core L T m j 0
      Z n ≤ Real.exp (-a * (energyUnit/T) * i) * Z (n-i) ∧
      Z (n-i) ≤ Real.exp (2 * (energyUnit/T) * i) * Z n := by
  obtain ⟨c,hc,rem⟩ := exists_removal_bound
  let δ := min 1 (c/4)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hK'⟩ := choose_sizes hd
  have hKr : (16:ℝ) ≤ K := by exact_mod_cast hK
  have hk : 0 < (K:ℝ) := by linarith
  obtain ⟨B,ε₁,hB,hε₁,rem⟩ := rem (1/8) (by norm_num) le_rfl
  obtain ⟨_,_,rfl,ins⟩ := Matter.insert
  obtain ⟨ε₂,hε₂,ins⟩ := ins δ hd
  let α := 1/(8*(K:ℝ)^3)
  have hB0 := one_pos.trans_le hB
  have hα : α ≤ 1/8 := by
    have : 1 ≤ (K:ℝ)^3 := one_le_pow₀ (by linarith)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hα0 : 0 < α := by unfold α; positivity
  refine ⟨c/2,B^3,α,min ε₁ ε₂,by positivity,by positivity,hα0,hα,by positivity,
    fun ρ T hρ hε hT => ?_⟩
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hε
  have rem := rem ρ T hρ ha hT
  have ins := ins ρ T hρ hb hT
  refine ⟨1,one_pos,fun L m n i x hL hn hn' hi hi' => ?_⟩
  have hL0 := one_pos.trans_le hL
  have hT0 := hT.1
  have hu := energyUnit_pos
  have hv := x.rep hρ
  let Z := fun j => fieldTrace x.core L T m j 0
  have hp (j) : 0 < Z j := Soft.canonical_pos hv.measurable hL0 hT0 m j
  have hiρ : ρ ≤ i := (le_mul_of_one_le_left hρ.le (one_le_pow₀ hB (n:=3))).trans hi
  have hiK : (i:ℝ)*K^3 ≤ ρ*L^3/8 := by
    refine (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ (K:ℝ)^3)).trans_eq ?_
    unfold α; field_simp
  obtain ⟨k,hk,hside,h16,hx,hx',hnx⟩ := fit hρ hL0 hB hK hK' hiK hi
  have hm : 0 < ρ*L^3 := by positivity
  have hier : (i:ℝ) ≤ n := hx.trans (hnx.trans (by linarith))
  have hin : i ≤ n := by exact_mod_cast hier
  have hcost (r : ℕ) (hr : r ≤ n) :=
    ins L m r x hL ((Nat.cast_le.mpr hr).trans (by linarith))
  have hu1 : 1 ≤ energyUnit := by linarith [energyUnit_ge]
  have hb' : B ≤ (L/k)^2*energyScale ρ := by
    have h1 : B ≤ (L/k)^2 := by nlinarith
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) hu1)
  have hde := rem L m n k hL x (by linarith) (by linarith) hk hb' h16
  rw [mul_div_assoc] at hde
  have ht : 0 < energyUnit/T := by positivity
  constructor
  · refine pay ht hc hd (min_le_right _ _) hx hx' hiρ (hnx.trans (by linarith))
      (hp (n-i)).le hde (fun j hj => ?_)
    have he := hcost (n-i) (Nat.sub_le _ _) j hj
    rw [mul_div_assoc δ,one_mul,energyScale] at he
    exact he
  · refine (hcost n le_rfl i hin).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hp n).le)
    rw [one_mul,energyScale,mul_div_assoc δ]
    have hd1 := (show δ ≤ 1 from min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_left (show δ*ρ ≤ i from
      (mul_le_of_le_one_left hρ.le hd1).trans hiρ) ht.le]

end Bulk.Dense
