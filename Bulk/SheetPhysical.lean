module

public import Bulk.SheetWindow
public import Gas.HighResidue
public import BoseGas2D.Gas.LowTemperature

/-! # One box threshold for the unit disk, including winding probabilities -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Disk

theorem uniform_boxes (Θ : ℝ) :
    ∃ ρ₀ L₀ d a W C v h y c U K : ℝ,
      1 ≤ ρ₀ ∧ 0 < L₀ ∧ 0 < d ∧ 0 < a ∧ 0 < W ∧ 0 < C ∧ 0 < v ∧
      0 < h ∧ 0 < y ∧ 0 < c ∧ 0 < U ∧ 0 < K ∧
      ∀ ρ ≥ ρ₀, ∀ T, 0 < T ∧ T ≤ Θ →
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → ρ * L^2 / 2 ≤ n+1 → (n+1:ℝ) ≤ 2*ρ*L^2 →
        0 < (partitionFunction (disk ρ) L T (n+1) 0).re ∧
        a ≤ superfluidFraction (disk ρ) L T (n+1) ∧
        (∀ x z : Plane, (densityMatrix (disk ρ) L T n x (x+z)).im = 0 ∧
          d * ρ * (1 + torusNorm L z) ^ (-(W/ρ)) ≤ (densityMatrix (disk ρ) L T n x (x+z)).re ∧
          (densityMatrix (disk ρ) L T n x (x+z)).re ≤ C * ρ * (1 + torusNorm L z) ^ (-(v*T/ρ))) ∧
        (∀ (z : Plane) (θ : ℝ), (∀ i, |θ*z i| ≤ Real.pi) →
          min (T * Real.log ((n+1:ℝ)^2)) (h * ρ * ‖z‖^2 * θ^2) ≤
            -T * Real.log ((twistedZ ρ L T (n+1) z θ).re /
              (partitionFunction (disk ρ) L T (n+1) 0).re)) ∧
        ∀ w : Fin 2 → ℤ, windProb ρ L T (n+1) w ≤
          U * (T/ρ) * Real.exp (-(((w 0:ℝ)^2 + (w 1:ℝ)^2)/(8 * (ρ/T)))) ∧
          ∀ s : ℝ, (∀ i, |(w i:ℝ)| ≤ s) →
            (s ≤ y*(ρ/T) ∨ (n+1:ℝ) ≤ y*(ρ/T) ∨
              ∃ u : Fin 2 → ℤ, ∀ i, |((w-(n+1) • u) i:ℝ)| ≤ y*(ρ/T)) →
            c * Real.exp (-(K*s^2/(ρ/T))) / (ρ/T) ≤ windProb ρ L T (n+1) w := by
  obtain ⟨r₁,d,a,W,C,v,L₁,hr₁,hd,ha,hW,hC,hv,hL₁,ho⟩ := inverse_boxes Θ
  obtain ⟨r₂,h,L₂,hr₂,hh,hL₂,htw⟩ := high_rigid Θ
  obtain ⟨r₃,y,c,U,K,L₃,hr₃,hy,hc,hU,hK,hL₃,hw⟩ := Sheet.winding_boxes Θ
  refine ⟨max r₁ (max r₂ r₃),max L₁ (max L₂ L₃),d,a,W,C,v,h,y,c,U,K+1,
    le_max_of_le_left hr₁,lt_max_of_lt_left hL₁,hd,ha,hW,hC,hv,hh,hy,hc,hU,by positivity,
    fun ρ hρ T ht n L hl hn hn' => ?_⟩
  simp only [max_le_iff] at hρ hl
  obtain ⟨h₁,h₂,h₃⟩ := hρ
  obtain ⟨hl₁,hl₂,hl₃⟩ := hl
  obtain ⟨hp,hf,hγ⟩ := ho ρ h₁ T ht n L hl₁ hn hn'
  have hw' := hw ρ h₃ T ht n L hl₃ hn hn'
  refine ⟨hp,hf,hγ,htw ρ h₂ T ht n L hl₂ hn hn',fun w =>
    ⟨(hw' w).1,fun s hs hrep => ?_⟩⟩
  exact boost_lower (n:=n+1) (hr₁.trans h₁) (hL₁.trans_le hl₁) ht.1 (Nat.succ_pos n)
    (by simpa using hn) hy hc hK (fun r => (hw' r).2) hs (by simpa only [Nat.cast_add,Nat.cast_one] using hrep)

end BoseGas2D.Gas.Disk
