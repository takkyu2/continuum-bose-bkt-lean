module

public import Bulk.SurfWindow
public import Bulk.RibbonCompact
public import Bulk.ThermalBounds
public import Bulk.Condensate

/-! # Uniform bounds in the middle and hot temperature ranges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology Fugacity AddOne
variable {h q ξ η u w r₀ M y : ℝ} {P : ℕ → ℝ}

open Ribbon

def cap (ε : ℝ) (S : Set ℝ) :=
  ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < L → 0 < T → ((n+1:ℕ):ℝ)/L^3 * strength v ^ 3 ≤ δ → K ≤ ((n+1:ℕ):ℝ) →
    ratio n L T ∈ S → spatialMoment v L T n 0 ≤ (fraction (Real.sqrt T*L) (n+1) + ε)*((n+1:ℕ):ℝ)

lemma middle (hD : 0 < D) (he : 0 < ε) (he1 : ε ≤ 1) :
    cap ε (Set.Icc (critical/2) D) := by
  have hr := half_pos critical_pos
  obtain ⟨δ,K,M,s,hδ,hK,hM,hs,h⟩ := window hD
    (show 0 < ε/5 by positivity) (by linarith)
  refine ⟨critical/2*δ^3,max M (D*K^3),by positivity,hM.trans (le_max_left _ _),?_⟩
  intro v L T n hv hL hT hi hn hx
  have hb := Real.sqrt_pos.mpr hT
  obtain ⟨hn,hk⟩ := max_le_iff.mp hn
  have hu := enough hD hL hT hx.2 hk
  have hq := Normal.scaled_legal hv hb
  have hmass : strength (Normal.scaled v (Real.sqrt T)) ≤ δ := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hδ.le
    apply le_of_mul_le_mul_left _ hr
    refine (mul_le_mul_of_nonneg_right hx.1 (pow_nonneg (strength_nn _) 3)).trans ?_
    rw [show ratio n L T = Normal.size n (Real.sqrt T*L) from rfl,Normal.gas hv hb hL]
    exact hi
  have hg := h _ _ _ hq hmass hu hn ((div_le_iff₀ (by positivity)).mp hx.2)
  have hf := finite hv hL hT hs.le n
  simp_rw [units hv hL hT,units Warm.zero_legal hL hT,scaled_zero] at hf
  have htest := (mul_le_mul_iff_left₀ (partZ_pos hq (mul_pos hb hL) _)).mp (hf.trans hg)
  have h1 := (mul_le_mul_iff_right₀ hs).mp (Real.exp_le_exp.mp htest)
  rwa [show 5*(ε/5) = ε by ring] at h1

lemma hot (he : 0 < ε) : cap ε (Set.Iic (critical/2)) := by
  have hr := half_pos critical_pos
  obtain ⟨δ,C,c,B,b,hδ,hC,hc,_,hb,h⟩ := Normal.finite hr (half_lt_self critical_pos)
  let A := Normal.radialBound C c 0
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  refine ⟨δ,max 1 (max (critical/2) (A*(critical/2)/ε)),hδ,le_max_left _ _,?_⟩
  intro v L T n hv hL hT hi hn hy
  have ht := Set.mem_Iic.mp hy
  obtain ⟨hu,hv'⟩ := max_le_iff.mp (max_le_iff.mp hn).2
  have hl := enough hr hL hT ht (K:=1) (by simpa using hu)
  have hd : Normal.size n L / thermal T ≤ critical/2 := by
    rw [Normal.thermal_eq hT,← Normal.scaled_size (Real.sqrt_pos.mpr hT) hL]
    exact ht
  obtain ⟨hw,hm,hg⟩ := h v hv n L T hL hT hl hd hi
  have hz := ((Normal.together hv hL hT hC hc hb hw hm hg).2.2.2.2.2.1 0).2
  rw [pow_zero,mul_one] at hz
  rw [Normal.thermal_eq hT] at hd
  refine hz.trans ((mul_le_mul_of_nonneg_left hd hA).trans ?_)
  exact ((div_le_iff₀' he).mp hv').trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (le_max_left _ _)) (by positivity))

end Bulk.Surf
