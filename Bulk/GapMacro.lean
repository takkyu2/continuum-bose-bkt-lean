module

public import Bulk.GapExchange
public import Bulk.GapModel
public import Bulk.TurnPair

/-! # A quantitative cycle bound for concentrated interactions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set
open scoped ENNReal



open Turn Route
open BoseGas2D.Gas (orbit)
variable {C ω : ℝ}

theorem cycles (Θ : ℝ) (hC : 0 < C) (hw : 0 < ω) :
    ∃ ρ₀ d : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ ∀ ρ ≥ ρ₀, ∀ v, Narrow v ρ C ω → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        let c := d/ρ
        c^2/2 ≤ pairProbability v L T n ∧
        c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) ∧
        c ≤ boseMean v L T (n+1)
          (fun π _ => if ∃ i, c*(n+1) ≤ ((orbit π i).card:ℝ) then 1 else 0) := by
  letI : ThermalWindow := ⟨Θ⟩
  letI : Regime := narrow hw
  obtain ⟨b,u,hc⟩ := calibrated
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 24) hc.bpos
  have hb0 := zero_lt_one.trans_le hb
  let p := 1/(16*(b:ℝ)^6)
  have hp : 0 < p := by unfold p;positivity
  have hs : (b:ℝ)^6 * (2*p) ≤ 1/8 := by
    unfold p; apply le_of_eq;field_simp;ring
  obtain ⟨D,ξ,hD,hξ,hcuts⟩ := exchange hc hp hs hC
  let d := (u:ℝ)/(2*((b:ℝ)*D)^3)
  have hu : 0 < u := hc.mpos
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max 1 (2/ξ),d,le_max_left _ _,hd,fun ρ hρ₀ v hn T ht => ?_⟩
  obtain ⟨hρ1,hξρ⟩ := max_le_iff.mp hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hT := ht.1
  have hv := hn.rep
  obtain ⟨m₀,hm₀⟩ := hn.kernels
  have hB : 1 / ρ < ξ := by
    rw [div_le_iff₀ hξ] at hξρ
    rw [div_lt_iff₀ hρ]
    linarith
  obtain ⟨L₁,hL₁,H⟩ := hcuts ρ T hρ hB (low_of_le hT ht.2)
  let c := d/ρ
  have hc0 : 0 < c := div_pos hd hρ
  refine ⟨max L₁ (max 4 (4/c)),lt_max_of_lt_left hL₁,fun n L hL hge hle => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hL1,h4,hs⟩ := hL
  have hL0 := hL₁.trans_le hL1
  have hbase : 0 ≤ Turn.base b u D L := by unfold Turn.base;positivity
  have he := Turn.lower_from m₀ hv hL0 hT hbase (n := n+1) long_nn
    (fun l hl => H L l n hL1 (narrowGas hw (hm₀ l hl)) hn.range hge hle)
  have hsize : 2*c*(n+1) ≤ Turn.base b u D L := by
    refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*c)) ?_
    apply le_of_eq
    unfold c d Turn.base
    field_simp
  have ht' := Turn.tag_from_long hv hL0 hT hc0 (hsize.trans he)
  obtain ⟨hp,hsize⟩ := Turn.many hρ1 hc0 h4 hs hge
  exact ⟨Turn.pair_from_tag hv hL0 hT hc0 hp hsize ht',ht',Turn.event_from_tag hv hL0 hT ht'⟩

end Bulk.Gap
