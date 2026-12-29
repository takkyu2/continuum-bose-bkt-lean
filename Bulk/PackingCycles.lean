module

public import Bulk.PackingExchange
public import Bulk.GapModel
public import Bulk.TurnPair

/-! # A density-independent cycle bound for concentrated interactions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gap

open MeasureTheory Set
open scoped ENNReal



open Turn Route
open BoseGas2D.Gas (orbit)
variable {C ω : ℝ}

theorem packed_cycles (Θ : ℝ) {V : ℝ} (hV : 0 < V) (hC : 0 < C) (hw : 0 < ω) :
    ∃ ρ₀ c L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < c ∧ 0 < L₀ ∧
      ∀ ρ ≥ ρ₀, ∀ v, Narrow v ρ C ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∀ T, 0 < T ∧ T ≤ Θ →
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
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
  have hp' : p ≤ 1 := by
    unfold p
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith [one_le_pow₀ hb (n:=6)]) |>.trans (by norm_num)
  obtain ⟨D,ξ,A,a,hD,hξ,hA,ha,L₁,hL₁,hcuts⟩ := packed_exchange hp hp' hs hC hV
  let c := (ξ/128)/(2*((b:ℝ)*D)^3)
  have hc0 : 0 < c := by unfold c;positivity
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < p/4 by positivity))
  refine ⟨max 1 (max (2*(u:ℝ)/ξ) d),c,max L₁ (max 4 (4/c)),
    le_max_left _ _,hc0,lt_max_of_lt_left hL₁,fun ρ hρ₀ v hn height T ht => ?_⟩
  simp only [max_le_iff] at hρ₀
  obtain ⟨hρ1,hξρ,hdρ⟩ := hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  have hT := ht.1
  have hv := hn.rep
  obtain ⟨m₀,hm₀⟩ := hn.kernels
  obtain ⟨u',hu',huρ,hsize⟩ := multiplicity hc hξ hρ hξρ
  have H := hcuts u' hu' ρ T hρ huρ (low_of_le hT ht.2) (hd ρ hdρ)
  intro n L hL hge hle
  simp only [max_le_iff] at hL
  obtain ⟨hL1,h4,hs⟩ := hL
  have hL0 := hL₁.trans_le hL1
  have hbase : 0 ≤ Turn.base b u' D L := by unfold Turn.base;positivity
  have he := Turn.lower_from m₀ hv hL0 hT hbase (n := n+1) long_nn
    (fun l hl => H L l n hL1 (narrowGas hw (hm₀ l hl)) hn.range height hge hle)
  have hsize : 2*c*(n+1) ≤ Turn.base b u' D L := by
    refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*c)) ?_
    unfold Turn.base c
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (L/(b*D))^3))
    field_simp
  have ht' := Turn.tag_from_long hv hL0 hT hc0 (hsize.trans he)
  obtain ⟨hp,hsize⟩ := Turn.many hρ1 hc0 h4 hs hge
  exact ⟨Turn.pair_from_tag hv hL0 hT hc0 hp hsize ht',ht',Turn.event_from_tag hv hL0 hT ht'⟩

end Bulk.Gap
