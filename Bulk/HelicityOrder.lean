module

public import Bulk.HelicityValues

/-! # Order of the thermodynamic envelopes and the low-temperature lower bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.NearIdeal
open MeasureTheory
open scoped ENNReal Nat
open Filter Topology
variable {v : Space → ℝ≥0∞} {L T ρ ε Δ d D a c : ℝ} {n N : ℕ}



lemma large (ρ : ℝ) :
    ∀ᶠ p in thermodynamic ρ, 0 < p.1 := (length_limit ρ).eventually (eventually_gt_atTop 0)

lemma bounded (hv : IsRepulsive v) (hT : 0 < T) (ρ : ℝ) :
    ∀ᶠ p in thermodynamic ρ, 0 ≤ sInf (helicityValues v T p) ∧
      sInf (helicityValues v T p) ≤ sSup (helicityValues v T p) ∧
      sSup (helicityValues v T p) ≤ 2*density p := by
  filter_upwards [large ρ] with p hp
  have hh := nonnegative hv hT hp
  have hn := occupied v T p
  obtain ⟨y,hy⟩ := occupied v T p
  have hl : ∀ z ∈ helicityValues v T p, 0 ≤ z := fun z hz => (hh z hz).1
  have hu : ∀ z ∈ helicityValues v T p, z ≤ 2*density p := fun z hz => (hh z hz).2
  exact ⟨le_csInf hn hl,(csInf_le ⟨0,hl⟩ hy).trans (le_csSup ⟨_,hu⟩ hy),csSup_le hn hu⟩

lemma envelopes (hv : IsRepulsive v) (hρ : 0 < ρ) (hT : 0 < T) :
    0 ≤ lowerHelicity v ρ T ∧ lowerHelicity v ρ T ≤ upperHelicity v ρ T ∧
      upperHelicity v ρ T ≤ 2*ρ := by
  have := boxes_exist hρ
  let F (p) := sInf (helicityValues v T p)
  let G (p) := sSup (helicityValues v T p)
  have h := bounded hv hT ρ
  have ht := (density_limit ρ).const_mul 2
  have he := ht.eventually (gt_mem_nhds (show 2*ρ < 2*ρ+1 by linarith))
  have hu : IsBoundedUnder (· ≤ ·) (thermodynamic ρ) G :=
    isBoundedUnder_of_eventually_le (a:=2*ρ+1) ((h.and he).mono fun _ hp =>
      hp.1.2.2.trans hp.2.le)
  have hf : IsBoundedUnder (· ≥ ·) (thermodynamic ρ) F :=
    isBoundedUnder_of_eventually_ge (a:=0) (h.mono fun _ hp => hp.1)
  have hg : IsBoundedUnder (· ≥ ·) (thermodynamic ρ) G :=
    isBoundedUnder_of_eventually_ge (a:=0) (h.mono fun _ hp => hp.1.trans hp.2.1)
  have hv' : IsBoundedUnder (· ≤ ·) (thermodynamic ρ) F :=
    isBoundedUnder_of_eventually_le (a:=2*ρ+1) ((h.and he).mono fun _ hp =>
      hp.1.2.1.trans (hp.1.2.2.trans hp.2.le))
  refine ⟨le_liminf_of_le hv'.isCoboundedUnder_ge (h.mono fun _ hp => hp.1),
    (liminf_le_liminf (h.mono fun _ hp => hp.2.1) hf hu.isCoboundedUnder_ge).trans
      (liminf_le_limsup hu hg),?_⟩
  have hh := isBoundedUnder_of_eventually_le (a:=2*ρ+1) (he.mono fun _ hp => hp.le)
  exact (limsup_le_limsup (h.mono fun _ hp => hp.2.2) hg.isCoboundedUnder_le hh).trans_eq
    ht.limsup_eq

lemma close (hρ : 0 < ρ) (ha : 0 < a) :
    ∀ᶠ p in thermodynamic ρ, |((p.2+1:ℕ):ℝ)/(ρ*p.1^3)-1| ≤ a := by
  have ht : Tendsto (fun p => |density p/ρ-1|) (thermodynamic ρ) (𝓝 0) := by
    simpa [div_self hρ.ne'] using (((density_limit ρ).div_const ρ).sub_const 1).abs
  filter_upwards [ht.eventually (ge_mem_nhds ha)] with p hp
  exact (le_of_eq (congrArg (fun r : ℝ => |r-1|) (show ((p.2+1:ℕ):ℝ)/(ρ*p.1^3) =
    density p/ρ by unfold density;ring))).trans hp

theorem positive (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) (he' : ε < 1) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ T, 0 < ρ → ρ ≤ ρ₀ → 0 < T →
      T ≤ (1-ε)*idealTemperature ρ → c*ρ ≤ lowerHelicity v ρ T := by
  obtain ⟨ρ₀,c,h₀,hc,hh⟩ := stiffness_bound hv hi he he'
  refine ⟨ρ₀,c,h₀,hc,?_⟩
  intro ρ T hρ hd hT ht
  have := boxes_exist hρ
  obtain ⟨L₀,hL₀,h⟩ := hh ρ T hρ hd hT ht
  have hu : ∀ᶠ p in thermodynamic ρ, sInf (helicityValues v T p) ≤ 2*(ρ+1) := by
    filter_upwards [bounded hv hT ρ,(density_limit ρ).eventually
      (ge_mem_nhds (show ρ < ρ+1 by linarith))] with p hp hp'
    exact hp.2.1.trans (hp.2.2.trans (by gcongr))
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge ?_
  filter_upwards [(length_limit ρ).eventually (eventually_ge_atTop L₀),
    close hρ (div_pos (deficit_range he he').1 (by norm_num : (0:ℝ)<8))] with p hl hn
  refine le_csInf (occupied v T p) ?_
  rintro _ ⟨z,hz,rfl⟩
  simpa only [hz,mul_one] using ((h p.1 p.2 hl hn).2.2 z).1

end Bulk.NearIdeal
