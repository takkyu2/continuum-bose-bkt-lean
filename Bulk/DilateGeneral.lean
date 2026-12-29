module

public import Bulk.DilateNear
public import Bulk.DilateAccess
public import Bulk.DilateOrder
public import Bulk.DilateTorque

/-! # Positive-temperature order for any fixed shape at weak coupling -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dilate

open MeasureTheory Module Set
open scoped ENNReal Pointwise

variable {b L t T ρ : ℝ} {n : ℕ} {v w : Space → ℝ≥0∞}

theorem arbitrary {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
    ∃ ρ₀ a d c s : ℝ, 1 ≤ ρ₀ ∧ 0 < a ∧ 0 < d ∧ 0 < c ∧ 0 < s ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2 * ρ * L^3 →
        orderBounds v ρ L T n a d c ∧ twistBounds v ρ L T n s := by
  obtain ⟨b,δ,hb,hδ,hshape⟩ := shape hw hn 1
  refine ⟨b^2,δ,by positivity,hδ,fun g hg hδ' => ?_⟩
  obtain ⟨hm,he,hB,hR,hc⟩ := hshape g hg hδ'
  let W := inner w b g
  obtain ⟨ρ₁,a,d,c,s,h₁,ha,hd,hc₀,hs,H⟩ := together 1 W hm he hB hR hc
  refine ⟨max 1 (ρ₁*b^3),a,d,c,s,le_max_left _ _,ha,hd,hc₀,hs,fun ρ hρ T hT => ?_⟩
  obtain ⟨hρ₀,hρ'⟩ := max_le_iff.mp hρ
  have hr := one_pos.trans_le hρ₀
  have hρ₁ := (le_div_iff₀ (by positivity : 0 < b^3)).mpr hρ'
  have hT₁ : 0 < T/b^2 ∧ T/b^2 ≤ 1 :=
    ⟨div_pos hT.1 (by positivity),(div_le_one (by positivity)).mpr hT.2⟩
  obtain ⟨L₁,hL₁,h⟩ := H _ hρ₁ _ hT₁
  letI : Profile := ⟨W,hm,he,hB,hR⟩
  have hu : IsRepulsive (Local.scaled W (ρ/b^3)) := Soft.repulsive (by positivity)
  have hv := repulsive hw hg hr
  have hr' := scale_law hb hg hr w
  refine ⟨max 3 (L₁/b),lt_max_of_lt_left (by norm_num),fun n L hL hN hN' => ?_⟩
  obtain ⟨hL₀,hL'⟩ := max_le_iff.mp hL
  have hL0 : 0 < L := by linarith
  have hL₁' : L₁ ≤ b*L := by rw [mul_comm];exact (div_le_iff₀ hb).mp hL'
  have hn₁ : ρ/b^3 * (b*L)^3 / 2 ≤ n+1 := by
    rwa [show ρ/b^3*(b*L)^3 = ρ*L^3 by field_simp]
  have hn₂ : (n+1:ℝ) ≤ 2 * (ρ/b^3) * (b*L)^3 := by
    rwa [show 2*(ρ/b^3)*(b*L)^3 = 2*ρ*L^3 by field_simp]
  obtain ⟨ho,ht⟩ := h n (b*L) hL₁' hn₁ hn₂
  exact ⟨order hb hv hu hr' hL0 hT.1 hd hN' ho,rigidity hb hv hu hr' hL0 hT.1 ht⟩

end Bulk.Dilate
