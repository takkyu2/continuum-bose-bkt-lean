module

public import Bulk.SheetCount
public import Bulk.SheetMass
public import Gas.WindBand
public import Gas.HighPoint

/-! # Gaussian lower bounds out to a fixed fraction of density divided by temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk Record Classical
open Bulk.RelayShift (price price_nn price_le price_meas near inside alpha alpha_pos)
variable {ρ L T D J : ℝ} {n : ℕ} {z : Plane} {w : Fin 2 → ℤ}

theorem winding_boxes (Θ : ℝ) :
    ∃ ρ₀ a c C K L₀ : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧ 0 < L₀ ∧
    ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
      ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤
        C * (T/ρ) * Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)/(8 * (ρ/T)))) ∧
        ∀ s : ℝ, s ≤ a*(ρ/T) → (∀ i, |(w i : ℝ)| ≤ s) →
          c * Real.exp (-(K*s^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T (n+1) w := by
  obtain ⟨u,a,L₀,hu,ha,hL₀,hs⟩ := supply Θ
  obtain ⟨v,C,L₁,hv,hC,_,hc⟩ := uniform_winding_upper Θ
  let H := max (4/a) ((4*(2+width)/a)^2)
  have hw := width_pos
  have hH : 0 < H := by unfold H; positivity
  have hα := alpha_pos
  refine ⟨max (max u v) (H*|Θ|),a/4,
    alpha^2/36 * Real.exp (-(12*(2+width)^2/a)),C,12/a,max L₀ L₁,
    le_max_of_le_left (le_max_of_le_left hu),by positivity,by positivity,hC,by positivity,
    lt_max_of_lt_left hL₀,fun ρ hρ T ht => ?_⟩
  obtain ⟨hρ',he⟩ := max_le_iff.mp hρ
  obtain ⟨hρu,hρv⟩ := max_le_iff.mp hρ'
  have hρ1 := hu.trans hρu
  have hρp := one_pos.trans_le hρ1
  have hT := ht.1
  have hB : 0 < ρ/T := by positivity
  have hh : H ≤ ρ/T :=
    (le_div_iff₀ hT).mpr ((mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self _)) hH.le).trans he)
  obtain ⟨l,hl,hl',h⟩ := hs ρ hρu T ht
  have h' := hc ρ hρv T ht
  intro n L hL hn hn' w
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hL
  refine ⟨h' n L h₁ hn hn' w,fun s hr hws => ?_⟩
  have hl0 : 4 ≤ l := by
    have e := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hh)
    exact_mod_cast (show (4:ℝ) ≤ l by linarith)
  obtain ⟨z,hz,hz0⟩ := coding
  have htest := calibrated ha hw hB ((le_max_right _ _).trans hh) (by linarith : s ≤ a*(ρ/T)/4)
    hws hl0 hl hl' z
  exact point_of_fare ha hB (charged hρ1 (hL₀.trans_le h₀) hT hn' hz (by unfold fare;positivity)
    (h L n h₀ hn hn' z hz0 _ htest))

theorem winding_window (Θ : ℝ) :
    ∃ ρ₀ a c C K : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧
    ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L^2 →
      ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤
        C * (T/ρ) * Real.exp (-(((w 0 : ℝ)^2 + (w 1 : ℝ)^2)/(8 * (ρ/T)))) ∧
        ∀ s : ℝ, s ≤ a*(ρ/T) → (∀ i, |(w i : ℝ)| ≤ s) →
          c * Real.exp (-(K*s^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T (n+1) w := by
  obtain ⟨ρ₀,a,c,C,K,L₀,hρ₀,ha,hc,hC,hK,hL₀,H⟩ := winding_boxes Θ
  exact ⟨ρ₀,a,c,C,K,hρ₀,ha,hc,hC,hK,fun ρ hρ T ht => ⟨L₀,hL₀,H ρ hρ T ht⟩⟩

end BoseGas2D.Gas.Sheet
