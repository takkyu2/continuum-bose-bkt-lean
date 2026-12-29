module

public import Bulk.PinnedProfile
public import Bulk.DilateGeneral

/-! # Uniform winding-event estimates for every nonzero repulsive shape -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

open Dilate

theorem sectors {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
    ∃ ρ₀ d C : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < C ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
          ∀ E : Set (Fin 3 → ℤ), C/L^3 ≤ sectorMean v L T (n+1) E (fun _ => 1) →
            sectorCycles v L T n E d := by
  obtain ⟨b,δ,hb,hδ,hshape⟩ := Dilate.shape hw hn 1
  refine ⟨b^2,δ,by positivity,hδ,fun g hg hδ' => ?_⟩
  obtain ⟨hm,he,hB,hR,hc⟩ := hshape g hg hδ'
  let W := inner w b g
  letI : Profile := ⟨W,hm,he,hB,hR⟩
  obtain ⟨ρ₁,d,C,h₁,hd,hC,H⟩ := at_profile 1 hc
  refine ⟨max 1 (ρ₁*b^3),d,C/b^3,le_max_left _ _,hd,by positivity,fun ρ hρ T hT => ?_⟩
  obtain ⟨hρ₀,hρ'⟩ := max_le_iff.mp hρ
  have hr := one_pos.trans_le hρ₀
  have hρ₁ := (le_div_iff₀ (by positivity : 0 < b^3)).mpr hρ'
  have hT₁ : 0 < T/b^2 ∧ T/b^2 ≤ 1 :=
    ⟨div_pos hT.1 (by positivity),(div_le_one (by positivity)).mpr hT.2⟩
  obtain ⟨L₁,hL₁,h⟩ := H _ hρ₁ _ hT₁
  have hu : IsRepulsive (Local.scaled W (ρ/b^3)) := Soft.repulsive (by positivity)
  have hv := repulsive hw hg hr
  have hr' := scale_law hb hg hr w
  refine ⟨max 3 (L₁/b),lt_max_of_lt_left (by norm_num),fun n L hL hN hN' E hE => ?_⟩
  obtain ⟨hL₀,hL'⟩ := max_le_iff.mp hL
  have hL0 : 0 < L := by linarith
  have hL₁' : L₁ ≤ b*L := by rw [mul_comm];exact (div_le_iff₀ hb).mp hL'
  have hn₁ : ρ/b^3 * (b*L)^3 / 2 ≤ n+1 := by
    rwa [show ρ/b^3*(b*L)^3 = ρ*L^3 by field_simp]
  have hn₂ : (n+1:ℝ) ≤ 2 * (ρ/b^3) * (b*L)^3 := by
    rwa [show 2*(ρ/b^3)*(b*L)^3 = 2*ρ*L^3 by field_simp]
  have hx : sectorMean (softCore (ρ/b^3)) (b*L) (T/b^2) (n+1) E =
      sectorMean (law w g ρ) L T (n+1) E := by
    funext F
    exact average hb hv hu hr' hL0 hT.1 (n+1) _
  have hi : C/(b*L)^3 ≤ sectorMean (softCore (ρ/b^3)) (b*L) (T/b^2) (n+1) E (fun _ => 1) := by
    rw [hx,mul_pow,div_mul_eq_div_div]
    exact hE
  have ho := h n (b*L) hL₁' hn₁ hn₂ E hi
  unfold sectorCycles at ho
  rw [hx] at ho
  exact ho

end Bulk.Pinned
