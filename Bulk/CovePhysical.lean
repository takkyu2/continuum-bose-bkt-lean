module

public import Bulk.CoveNear
public import Bulk.CoveTension

/-! # A positive chemical potential when the density exceeds the ideal critical value -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open AddOne Surf

theorem chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ (d D T : ℝ), 0 < d → d ≤ D → 0 < T → T ≤ 1 →
      critical * (Real.sqrt T)^3 ≤ (1-ε)*d →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ D*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      0 < Z n ∧ 0 < Z (n+1) ∧ a*(Real.sqrt T)^3 ≤ T*Real.log (Z n/Z (n+1)) := by
  obtain ⟨a,ha,hl⟩ := chain_loss hv hi
  obtain ⟨θ,hθ,hq⟩ := choose_pairs ha he he'
  refine ⟨θ,hθ,fun d D T hd hD hT ht hcrit => ?_⟩
  obtain ⟨j,hj,hj₁,hj₂⟩ := hq T hT ht
  obtain ⟨K,hK⟩ := eventually_atTop.mp (near hv (hd.trans_le hD) hT
    (show 0 < θ*√T by positivity) (2*j))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (price hT (show 0 < ε*d/4 by positivity) (2*j))
  refine ⟨max 1 (max K B),le_max_left _ _,?_⟩
  intro L n hL hn hn' Z₀
  obtain ⟨hL,hw⟩ := max_le_iff.mp hL
  obtain ⟨hk,hb⟩ := max_le_iff.mp hw
  have hp := zero_lt_one.trans_le hL
  have hz : ∀ m, 0 < Z₀ m := Tag.partition_pos hv hp hT
  refine ⟨hz _,hz _,?_⟩
  suffices h : Real.exp (θ*√T) ≤ Z₀ n/Z₀ (n+1) by
    rw [show θ*√T^3 = T*(θ*√T) by rw [pow_succ,Real.sq_sqrt hT.le];ring]
    exact mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (div_pos (hz _) (hz _))).mpr h) hT.le
  by_contra! hc
  have hr := hK L hk n hn' hc
  have h : ∀ i, n+1 ≤ i → i ≤ n+2*j+1 → Z₀ i ≤ (1+ε/4)*Z₀ (n+2*j+1) := by
    intro i hi hi'
    refine (hr i hi hi').trans (mul_le_mul_of_nonneg_right ?_ (hz _).le)
    rwa [← mul_assoc 2 θ]
  have ha₀ := hl L T n j 0 0 hp hT ht
  dsimp only at ha₀
  rw [density_diag hv hp hT] at ha₀
  have h₁ : ((n:ℝ)+1)/L^3 ≤ (((n+2*j:ℕ):ℝ)+1)/L^3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hd' : d ≤ (((n+2*j:ℕ):ℝ)+1)/L^3 :=
    (show d ≤ ((n:ℝ)+1)/L^3 from (le_div_iff₀ (by positivity)).mpr (by simpa using hn)).trans h₁
  exact tension (Z:=Z₀) (U:=fun i => rate L T i 0 0) hz (fun i => rate_nn hT _ _ _ _)
    he he' hd hd' (by positivity) h₁ ((hB L hb).trans (by linarith only [hcrit]))
    (Real.exp_pos _).le hj₁ ha₀ h

end Bulk.Cove
