module

public import Bulk.ReefLocal

/-! # Chemical potential proportional to the actual density throughout the subcritical range -/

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
variable {D d₀ θ x η δ : ℝ}

theorem uniform_chemical {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ d₀ a : ℝ, 0 < d₀ ∧ 0 < a ∧ ∀ d D T η : ℝ, 0 < d → d ≤ D → D ≤ d₀ → 0 < T → 0 < η →
      critical*(Real.sqrt T)^3 ≤ (1-ε)*d →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L →
      d*L^3 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ D*L^3 →
      let Z := fun k => (partitionFunction v L T k 0).re
      let ρ := ((n+1:ℕ):ℝ)/L^3
      0 < Z n ∧ 0 < Z (n+1) ∧ a*ρ ≤ T*Real.log (Z n/Z (n+1)) ∧
        T*Real.log (Z n/Z (n+1)) ≤ (2*strength v+η)*ρ := by
  obtain ⟨d₀,a,hd₀,ha,hf⟩ := fixed hv hi he he'
  refine ⟨d₀,a/2,hd₀,by positivity,?_⟩
  intro d D T η hd hD hD' hT hη hc
  obtain ⟨s,hs,hs',hu⟩ := size_interval hi hη hd
  have hn (x : ℝ) (hx : d ≤ x) (hx' : x ≤ D) :
      ∀ᶠ L : ℝ in atTop, NearDensity v T a η s x L := by
    have hp := hd.trans_le hx
    have hb := hc.trans (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he'.le))
    have hcost := hu.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hη.le) (by norm_num))
    exact on_interval hv hT ha hη hp hs (hs'.trans hx) hcost (hf x T hp (hx'.trans hD') hT hb)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (finite_cover hd hs hn)
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro L n hL hl hu Z₀ ρ
  have hm := max_le_iff.mp hL
  have hp := one_pos.trans_le hm.1
  have hr : d ≤ ρ := (le_div_iff₀ (by positivity)).mpr hl
  have hr' : ρ ≤ D := (div_le_iff₀ (by positivity)).mpr hu
  obtain ⟨x,_,hx,hx',hb⟩ := hK L hm.2 ρ hr hr'
  have hz := Tag.partition_pos hv hp hT
  exact ⟨hz _,hz _,hb n hx hx'⟩

end Bulk.Reef
