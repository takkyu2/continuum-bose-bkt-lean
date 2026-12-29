module

public import Bulk.PinnedDilate
public import Bulk.WindLow

/-! # Macroscopic tagged cycles and distinct pairs at fixed total winding, including zero -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

lemma one_sector (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (w : Fin 3 → ℤ) :
    sectorMean v L T n {w} (fun _ => 1) = windProb v L T n w := by
  unfold sectorMean windProb
  congr 1
  funext π u
  simp

lemma volume_beats {L T ρ C c : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hC : 0 < C) (hc : 0 < c) (hl : (C/c)^2 * (ρ/T)^3 ≤ L) :
    C/L^3 ≤ c/(Real.sqrt (ρ*L/T))^3 := by
  have hL0 := one_pos.trans_le hL
  have h1 := hl.trans (le_self_pow₀ hL (by decide : 3 ≠ 0))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h1
  calc
    _ = C^2 * (ρ/T)^3 * L^3 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
      ring
    _ ≤ L^3*c^2 * L^3 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

theorem central {w : Space → ℝ≥0∞} (hw : IsRepulsive w) (hn : 0 < strength w) :
    ∃ Θ δ : ℝ, 0 < Θ ∧ 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ →
    ∃ ρ₀ d c h : ℝ, 1 ≤ ρ₀ ∧ 0 < d ∧ 0 < c ∧ 0 < h ∧ ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      let v := fun x => ENNReal.ofReal (g/ρ) * w x
      ∃ L₀ : ℝ, 2 < L₀ ∧ ∀ (n : ℕ) (L : ℝ), L₀ ≤ L →
        ρ * L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^3 →
        let B := ρ*L/T
        ∀ m : Fin 3 → ℤ, (m 0 : ℝ)^2 + (m 1 : ℝ)^2 + (m 2 : ℝ)^2 ≤ h*B →
          c / (Real.sqrt B)^3 ≤ windProb v L T (n+1) m ∧ sectorCycles v L T n {m} d := by
  obtain ⟨Θ₁,δ₁,hΘ₁,hδ₁,H₁⟩ := sectors hw hn
  obtain ⟨Θ₂,δ₂,hΘ₂,hδ₂,H₂⟩ := Winding.low hw hn
  refine ⟨min Θ₁ Θ₂,min δ₁ δ₂,by positivity,by positivity,fun g hg hδ => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ
  obtain ⟨ρ₁,d,C,hρ₁,hd,hC,h₁'⟩ := H₁ g hg h₁
  obtain ⟨ρ₂,c,_,a,_,_,hρ₂,hc,_,ha,_,_,h₂'⟩ := H₂ g hg h₂
  refine ⟨max ρ₁ ρ₂,d,c,a,hρ₁.trans (le_max_left _ _),hd,hc,ha,fun ρ hρ T ht => ?_⟩
  obtain ⟨hρa,hρb⟩ := max_le_iff.mp hρ
  obtain ⟨hTa,hTb⟩ := le_min_iff.mp ht.2
  obtain ⟨L₁,hL₁,hA⟩ := h₁' ρ hρa T ⟨ht.1,hTa⟩
  obtain ⟨L₂,hL₂,hB⟩ := h₂' ρ hρb T ⟨ht.1,hTb⟩
  refine ⟨max L₁ (max L₂ ((C/c)^2 * (ρ/T)^3)),lt_max_of_lt_left hL₁,
    fun n L hL hl hu m hm => ?_⟩
  rw [max_le_iff,max_le_iff] at hL
  obtain ⟨hl₁,hl₂,hl₃⟩ := hL
  have h3 := (((hB n L hl₂ hl hu).1 m).2 hm)
  refine ⟨h3,hA n L hl₁ hl hu {m} ?_⟩
  rw [one_sector]
  exact (volume_beats (one_pos.trans_le (hρ₁.trans hρa)) (by linarith) ht.1 hC hc hl₃).trans h3

end Bulk.Pinned
