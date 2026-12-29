module

public import Bulk.ThermalNormal
public import Bulk.DilateGeneral

/-! # Low and high temperatures for the same fixed repulsion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Normal

open MeasureTheory Filter Topology
open BoseGas2D.Gas BoseGas2D.Gas.Disk
open scoped ENNReal

variable {w : Space → ℝ≥0∞} {g ρ : ℝ}

lemma scaled_strength (hw : IsRepulsive w) (hg : 0 < g) (hρ : 0 < ρ) :
    strength (Dilate.law w g ρ) = (g/ρ)*strength w := by
  rw [← mass_eq (Dilate.repulsive hw hg hρ),← mass_eq hw]
  simp only [Dilate.law,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ g/ρ),
    integral_const_mul]

lemma small_gas (hw : IsRepulsive w) (hg : 0 < g) {δ : ℝ} (hδ : 0 < δ)
    (hρ : 1 ≤ ρ) (h : (g*strength w)^3/δ ≤ ρ) :
    ρ * strength (Dilate.law w g ρ) ^ 3 ≤ δ := by
  have hρ' := one_pos.trans_le hρ
  rw [scaled_strength hw hg hρ']
  calc
    _ = (g*strength w)^3 / ρ^2 := by field_simp
    _ ≤ δ := (div_le_iff₀ (by positivity)).mpr
      (((div_le_iff₀' hδ).mp h).trans (mul_le_mul_of_nonneg_left (by nlinarith) hδ.le))

theorem two_phases {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
    ∀ ε : ℝ, 0 < ε →
    ∃ ρ₀ a d c s C h B b : ℝ, ∃ D : ℕ → ℝ,
      1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ 0 < s ∧
      0 < C ∧ 0 < h ∧ 0 < B ∧ 0 < b ∧ (∀ k, 0 < D k) ∧
      ∀ ρ ≥ ρ₀, let v := fun x => ENNReal.ofReal (g/ρ) * w x
      (∀ T, 0 < T ∧ T ≤ Θ →
        ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
          ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
          orderBounds v ρ L T n a d c ∧ twistBounds v ρ L T n s) ∧
      ∀ T, (1+ε)*idealTemperature ρ ≤ T →
        ∀ (n : ℕ) (L : ℝ), 1 ≤ Real.sqrt T * L →
          ((n+1:ℕ):ℝ) ≤ (1+ε)*ρ*L^3 → normalBounds v L T n C h B b D := by
  obtain ⟨Θ,δ,hΘ,hδ,hlow⟩ := Dilate.arbitrary hw hn
  refine ⟨Θ,δ,hΘ,hδ,fun g hg hgd ε hε => ?_⟩
  obtain ⟨r,a,d,c,s,hr,ha,hd,hc,hs,h⟩ := hlow g hg hgd
  obtain ⟨z,C,t,B,b,D,hz,hC,ht,hB,hb,hD,hhigh⟩ := above_ideal hε
  refine ⟨max r ((g*strength w)^3/z),a,d,c,s,C,t,B,b,D,
    hr.trans (le_max_left _ _),ha,hd,hc,hs,hC,ht,hB,hb,hD,fun ρ hρ => ?_⟩
  obtain ⟨hρ₁,hρ₂⟩ := max_le_iff.mp hρ
  have hp := hr.trans hρ₁
  have hp' := one_pos.trans_le hp
  exact ⟨h ρ hρ₁,fun T => hhigh _ (Dilate.repulsive hw hg hp') ρ T hp' (small_gas hw hg hz hp hρ₂)⟩

end Bulk.Normal
