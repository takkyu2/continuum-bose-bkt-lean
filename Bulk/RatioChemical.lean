module

public import Bulk.RatioRoom
public import Bulk.RatioLog
public import Bulk.RatioLimit
public import Bulk.DenseCost

/-! # The chemical potential has order density, down to one particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Filter Topology Tag LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T d D z : ℝ} {n m j : ℕ}

theorem small (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T)
    (hL : max 1 (Real.sqrt (1/T)) ≤ L) (hn : (n:ℝ) ≤ d*L^3) :
    slow (fun i => (partitionFunction v L T i 0).re) (increment v d T / L^3) n :=
  fun _ hi => control hv hd hT hL ((Nat.cast_le.mpr hi).trans hn)

theorem continuous (hv : IsRepulsive v) (hd : 0 < d) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (n : ℕ), max 1 (Real.sqrt (1/T)) ≤ L →
      ((n+2:ℕ):ℝ) ≤ d*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      Z (n+1)/Z (n+2) ≤ Z n/Z (n+1) + C/L^3 :=
  ⟨_,increment_pos v hd hT,fun _ _ => control hv hd hT⟩

set_option maxHeartbeats 550000 in
theorem chemical (hv : IsRepulsive v) (hi : 0 < strength v) {A : ℝ} (hA : 0 < A) :
    ∃ d₀ a C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧
    ∀ d T : ℝ, 0 < d → d ≤ d₀ → 0 < T → T ≤ A*d →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℝ) (n : ℕ), K ≤ L →
      d*L^3/2 ≤ n+1 → (n+1:ℝ) ≤ 2*d*L^3 →
      let Z := fun j => (partitionFunction v L T j 0).re
      let Δ := -T * Real.log (Z (n+1)) + T * Real.log (Z n)
      0 < Z n ∧ 0 < Z (n+1) ∧ a*d ≤ Δ ∧ Δ ≤ C*d := by
  obtain ⟨d₀,a,C,H,α,hd₀,ha,hC,hH,hα,hα',hc⟩ := Dense.cost_window hv hi hA
  refine ⟨d₀/2,a/2,2*C,by positivity,by positivity,by positivity,fun d T hd hd' hT ht => ?_⟩
  obtain ⟨K₁,_,h₁⟩ := hc d T hd (by linarith) hT ht
  obtain ⟨K₂,_,h₂⟩ := hc (2*d) T (by positivity) (by linarith) hT (by nlinarith)
  obtain ⟨k,hk,hk'⟩ := width hH hd
  have hδ := increment_pos v (show 0 < 4*d by positivity) hT
  have he := slack_pos (mul_pos ha hd) (mul_pos hC hd) hT
  obtain ⟨K₃,hK₃,h₃⟩ := room hd hα hδ he k
  refine ⟨max K₃ (max K₁ (max K₂ (Real.sqrt (1/T)))),hK₃.trans (le_max_left _ _),
    fun L n hL hn hn' => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hl₃,hl₁,hl₂,hls⟩ := hL
  have hl := hK₃.trans hl₃
  have hl0 := one_pos.trans_le hl
  obtain ⟨hwidth,hsmall⟩ := h₃ L hl₃
  obtain ⟨hkn,hnk,hfit⟩ := fits hα' hd hl0 hwidth hk hn hn'
  let Z := fun i => (partitionFunction v L T i 0).re
  have hz : ∀ i, 0 < Z i := partition_pos hv hl0 hT
  have hN : ((n+1:ℕ):ℝ) ≤ 2*d*L^3 := by simpa using hn'
  have hnf : d*L^3/2 ≤ ((n+1:ℕ):ℝ) := by simpa using hn
  have hhi := (h₁ L (n+1) k hl₁ hnf hN hk' hwidth).2.2.2
  have hlo : a*d*k ≤ -T*Real.log (Z (n+k)) + T*Real.log (Z n) := by
    rcases hfit with h|h
    · simpa only [Nat.add_sub_cancel,Z] using (h₁ L (n+k) k hl₁ h.1 h.2 hk' hwidth).2.2.1
    have hw : H ≤ k*Real.sqrt (2*d) := hk'.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
    have hx : (k:ℝ) ≤ α*(2*d)*L^3 := by linarith [show 0 < α*d*L^3 by positivity]
    have hbig := (h₂ L (n+k) k hl₂ h.1 h.2 hw hx).2.2.1
    rw [Nat.add_sub_cancel] at hbig
    exact le_trans (by nlinarith [show 0 ≤ a*d*k by positivity]) hbig
  have hδ' : 0 ≤ increment v (4*d) T / L^3 := by positivity
  have hu {n : ℕ} := small (n:=n) hv (show 0 < 4*d by positivity) hT (max_le hl hls)
  have hp := hu hnk
  have hm := hu (n:=n+1) (by linarith [show 0 < d*L^3 by positivity])
  refine ⟨hz _,hz _,?_⟩
  have han := cost hT hz (lower hT hz hk hδ' hp hlo) (upper hT hz hk hδ' hkn hm hhi) hsmall
  rw [show a*d/2 = a/2*d by ring,← mul_assoc 2 C d] at han
  exact han

end Bulk.AddOne
