module

public import Bulk.PinnedPacking
public import Bulk.PinnedFrom
public import Bulk.GapModel
public import Bulk.TurnGrow
public import Bulk.PinnedLimit

/-! # A concentrated potential admits pinning above an inverse-volume threshold -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

theorem packed_long {V R ω : ℝ} (Θ : ℝ) (hV : 0 < V) (hR : 0 < R) (hw : 0 < ω) :
    ∃ ρ₀ c C : ℝ, 1 ≤ ρ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ R ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
          ∀ E : Event, C/L^3 ≤ prob E v L T (n+1) →
            prob E v L T (n+1) * (c*(n+1)) ≤
              value E v L T (n := n+1) longest := by
  let _ : ThermalWindow := ⟨Θ⟩
  let _ : Regime := narrow hw
  obtain ⟨b,u,hc⟩ := calibrated
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 24) hc.bpos
  have hb0 := zero_lt_one.trans_le hb
  let p := 1/(16*(b:ℝ)^102)
  have hp : 0 < p := by unfold p;positivity
  have hp' : p ≤ 1 := by
    unfold p;rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hb (n := 102)]
  have hs : Sieve.Fine b p := by
    refine ⟨hp.le,hp',?_⟩
    unfold p; apply le_of_eq;field_simp;ring
  obtain ⟨D,ξ,A,a,hD,hξ,hA,ha,h⟩ := Gap.sector_exchange hp hp' hs hR hV
  have ht : Filter.Tendsto (fun ρ : ℝ => A * Real.exp (-(a*ρ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)).const_mul A
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (ht.eventually_le_const (show 0 < p/4 by positivity))
  let c := ξ/512/((b:ℝ)*D)^3
  have hc0 : 0 < c := by unfold c;positivity
  refine ⟨max 1 (max d (2*u/ξ)),c,8*ξ/c,le_max_left _ _,hc0,by positivity, fun ρ hρ₀ v hn height T hT => ?_⟩
  obtain ⟨hρ1,hρd,hρu⟩ : 1 ≤ ρ ∧ d ≤ ρ ∧ 2*u/ξ ≤ ρ := by simpa only [max_le_iff] using hρ₀
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨m,hm,hmξ,hξm⟩ := multiplicity hc hξ hρ hρu
  obtain ⟨L₀,hL₀,hLmesh⟩ := h m hm ρ T hρ hmξ (low_of_le hT.1 hT.2) (hd ρ hρd)
  refine ⟨L₀,hL₀, fun n L hL h₁ h₂ E hE => ?_⟩
  have hL0 := hL₀.trans_le hL
  have hv := hn.rep
  obtain ⟨m₀,hm₀⟩ := hn.kernels
  have hp0 := prob_nn E hv hL0 hT.1 (n+1)
  have ht' : 2*(c*(n+1)) ≤ threshold b m D L := by
    calc
      _ ≤ 2*(c*(2*ρ*L^3)) := by gcongr
      _ = ξ/128*ρ*(L/((b:ℝ)*D))^3 := by unfold c;ring
      _ ≤ threshold b m D L := by unfold threshold;gcongr
  have hm' : (m:ℝ) ≤ ξ*ρ := ((div_lt_iff₀ hρ).mp hmξ).le
  have hcost : 4*(m:ℝ) ≤ prob E v L T (n+1) * (c*(n+1)) := by
    calc
      _ ≤ 4*(ξ*ρ) := by gcongr
      _ = (8*ξ/c/L^3)*(c*(ρ*L^3/2)) := by field_simp;ring
      _ ≤ _ := by gcongr
  have hb' := normalized hv hL0 hT.1 (physical_from m₀ E hv hL0 hT.1
    (a := threshold b m D L) (c := 4*m) (n := n+1) (fun l hl => by
      obtain ⟨P₀,hP⟩ := hLmesh L l n hL (narrowGas hw (hm₀ l hl)) hn.range height h₁ h₂
      exact ⟨P₀,fun P hh => hP P hh E⟩))
  linarith only [hb',hcost,mul_le_mul_of_nonneg_left ht' hp0]

end Bulk.Pinned
