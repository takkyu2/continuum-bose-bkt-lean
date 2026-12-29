module

public import Bulk.PinnedCycle
public import Bulk.SurgeLong

/-! # Conditional cycles for concentrated repulsions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

theorem robust_sectors {V R ω : ℝ} (Θ : ℝ) (hV : 0 < V) (hR : 0 < R) (hw : 0 < ω) :
    ∃ ρ₀ d C : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ v, Gap.Narrow v ρ R ω →
      (∀ x, v x ≤ ENNReal.ofReal (V*ρ^2)) → ∀ T, 0 < T ∧ T ≤ Θ →
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
          ∀ E : Event, 2 * Surge.shock (L/C) ≤ prob E v L T (n+1) →
            sectorCycles v L T n E d := by
  obtain ⟨ρ₀,c,C,hρ₀,hc,hC,h⟩ := robust_long Θ hV hR hw
  let d := c/2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨ρ₀,d,C,hρ₀,hd,hC,fun ρ hρ v hnar height T ht => ?_⟩
  obtain ⟨L₀,hL₀,hL⟩ := h ρ hρ v hnar height T ht
  refine ⟨max 4 (max L₀ (4/d)),lt_max_of_lt_left (by norm_num),fun n L hl hn hm E hE => ?_⟩
  rw [max_le_iff,max_le_iff] at hl
  obtain ⟨h4,hL',hs⟩ := hl
  have hv := hnar.rep
  obtain ⟨hn',hn''⟩ := many (hρ₀.trans hρ) hd h4 hs hn
  refine cycles hv (by linarith) ht.1 hd hn' hn'' ?_
  rw [show 2*d = c by unfold d;ring]
  exact hL n L hL' hn hm E hE

end Bulk.Pinned
