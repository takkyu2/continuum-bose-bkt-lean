module

public import Bulk.LapGather
public import Bulk.LapThreshold
public import Bulk.RotorRanks

/-! # All integer translates of the linear window and the displacement of their cycles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lap

open MeasureTheory Filter Topology Set Limit Tag
open BoseGas2D.Gas (pairSum part orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T ρ D A : ℝ} {n : ℕ}

open Classical Winding

set_option maxHeartbeats 660000 in
theorem near (r : ℕ) [NeZero r] (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) :
    ∃ d₀ u y a : ℝ, 0 < d₀ ∧ 0 < u ∧ 0 < y ∧ 0 < a ∧
    ∀ d T H : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d → 0 < H →
    ∃ q K : ℝ, 0 < q ∧ q < K ∧ 1 ≤ K ∧
    ∀ (L : ℝ) (n : ℕ), K ≤ L → d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      ∀ w b : Fin 3 → ℤ, (∀ i, |(w i:ℝ)| ≤ a*(d*L/T)) →
      let t := w+(n+1) • b
      let P := windProb v L T (n+1) t
      0 < P ∧ sectorCycles v L T n {t} u ∧ sectorRanks r v L T n {t} y ∧
        Winding.prob v L T (slice (n:=n+1) t (running L q b)) ≤ Real.exp (-(H*L))*P ∧
        (b ≠ 0 → (y-Real.exp (-(H*L)))*P ≤
          Winding.prob v L T (slice (n:=n+1) t (together r y))) := by
  obtain ⟨d₁,u,y,a₁,hd₁,hu,hy,ha₁,h₁⟩ := Roll.fixed_accessible r hv hi hA
  obtain ⟨d₂,a₂,c,C,hd₂,ha₂,hc,hC,h₂⟩ := Roll.fixed_gaussian hv hi hA
  let a := min a₁ a₂
  have ha : 0 < a := by unfold a;positivity
  refine ⟨min d₁ d₂,u,y,a,by positivity,hu,hy,ha,fun d T H hd hd' hT ht hH => ?_⟩
  obtain ⟨hl,hr⟩ := le_min_iff.mp hd'
  obtain ⟨K₁,hK₁,h₁⟩ := h₁ d T hd hl hT ht
  obtain ⟨K₂,_,h₂⟩ := h₂ d T hd hr hT ht
  obtain ⟨D,K₃,hD,h₃⟩ := relative hd hT ha hH (factor_pos hT) hc hC
  let q := cutoff v d D T
  let Y := max K₁ (max K₂ (max K₃ (Real.sqrt (1/T))))
  have hY : 1 ≤ Y := hK₁.trans (le_max_left _ _)
  refine ⟨q,max Y (q+1),cutoff_pos v d hD hT,
    lt_max_of_lt_right (lt_add_one _), hY.trans (le_max_left _ _),fun L n hL hn hn' w b hw => ?_⟩
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp hL
  have hl1 := hY.trans h₄
  have hl0 := one_pos.trans_le hl1
  have hq : q < L := (lt_add_one _).trans_le h₅
  simp only [Y,max_le_iff] at h₄
  obtain ⟨hl₁,hl₂,hl₃,hs⟩ := h₄
  have hB : 0 < d*L/T := by positivity
  obtain ⟨hp,hc',hy'⟩ := h₁ L n hl₁ hn hn' {w} ⟨w,rfl,fun i =>
    (hw i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le)⟩
  have hg := h₂ L n hl₂ hn hn' (a*(d*L/T)) (by positivity)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le) w hw
  have hrel := (h₃ L hl1 hl₃).trans (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)
  have hf := drift_error (n:=n) hv hd hD hT (max_le hl1 hs) (by simpa using hn') hrel b
  obtain ⟨hx,hy''⟩ := translated hv hl0 hT b hc' hy'
  refine ⟨?_,hx,hy'',hf,fun hb => gather hv hl0 hT hy'' hf hq hb⟩
  rw [Winding.mass_one] at hp
  rw [boost_prob hv hl0 hT (Nat.succ_pos _)]
  exact mul_pos (Real.exp_pos _) hp

end Bulk.Lap
