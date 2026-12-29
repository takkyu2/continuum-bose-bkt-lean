module

public import Bulk.ReefWidth
public import Bulk.ReefReturn

/-! # A uniform positive chemical potential between the two low-temperature scales -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}
open Surf
variable {p q : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}

theorem middle (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ θ a : ℝ, 0 < θ ∧ 0 < a ∧
    ∀ d D T : ℝ, 0 < d → d ≤ 1 → d ≤ D → d ≤ T → (√T)^3 ≤ θ*d →
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ D*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      a*d ≤ T*Real.log (Z n/Z (n+1)) := by
  obtain ⟨b,hb,hb',hc⟩ := coefficients hv hi
  have hcrit := critical_pos
  let a := Real.log (1+b/4)/4
  have ha : 0 < a := div_pos (Real.log_pos (by linarith)) (by norm_num)
  refine ⟨min (1/32) (b/(16*critical)),a,by positivity,ha,?_⟩
  intro d D T hd hd' hD ht hs
  have hT := hd.trans_le ht
  have h₁ : 32 ≤ d*(1/T)*√(1/T) := by
    rw [cold_bound hT]
    linarith [hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)]
  have h₂ : critical * (√T)^3 ≤ b*d/16 := by
    have hh := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le)
    rw [div_mul_eq_mul_div] at hh
    linarith [(le_div_iff₀ (by positivity)).mp hh]
  obtain ⟨k,hk,hk'⟩ := budget hd hT ht hb
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Cove.near hv (hd.trans_le hD) hT
    (show 0 < a*d/T by positivity) k)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (price hT (show 0 < b*d/16 by positivity) k)
  refine ⟨max 1 (max (√(1/T)) (max K B)),le_max_left _ _,?_⟩
  intro L n hL hn hn' Z₀
  simp only [max_le_iff] at hL
  obtain ⟨hl,hL,hk₀,hb₀⟩ := hL
  have hp := zero_lt_one.trans_le hl
  have hz : ∀ m, 0 < Z₀ m := Tag.partition_pos hv hp hT
  suffices h : Real.exp (a*d/T) ≤ Z₀ n/Z₀ (n+1) by
    rw [mul_comm T]
    exact (div_le_iff₀ hT).mp ((Real.le_log_iff_exp_le (div_pos (hz _) (hz _))).mpr h)
  by_contra! hh
  have hr := hK L hk₀ n hn' hh
  have h : ∀ i, n+1 ≤ i → i ≤ n+k+1 → Z₀ i ≤ (1+b/4)*Z₀ (n+k+1) := by
    intro i hi hi'
    exact (hr i hi hi').trans (mul_le_mul_of_nonneg_right hk' (hz _).le)
  have hn₀ : d*L^3 ≤ ((n+k+1:ℕ):ℝ) := hn.trans (by exact_mod_cast (show n+1 ≤ n+k+1 by omega))
  have hd₀ := (le_div_iff₀ (show 0 < L^3 by positivity)).mpr hn₀
  have hr' : ((n:ℝ)+1)/L^3 ≤ ((n+k+1:ℕ):ℝ)/L^3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  exact pressure (Z:=Z₀) (R:=fun i => Cove.rate L T i 0 0) hz (fun i => rate_nn hT _ i _ _)
    hb hb' hd hd₀ (by positivity) hr' ((hB L hb₀).trans (by linarith only [h₂]))
    (hc d L T n k hd hd' hp hT hL h₁ hk hn₀) h

end Bulk.Reef
