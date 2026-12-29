module

public import Bulk.FirthScale

/-! # A supply of separated long labels at any fixed excess over the critical density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Firth
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}

open Classical Unfold
open BoseGas2D.Gas.LoopBounds (blockNext)
open Quay (sample many mobile)
open Cape (visits region tiltAt)
open Cove (Vec)
open Porch (rotate population slice)
open Channel (Scale dilute twice)
open Cane (Separated)
open Tide (zone)
open Shoal (Inside)
open Basin (fac)
open Pier (size)
open Metric (ball)
open Deck (flag)
variable {ρ γ σ a₁ x₀ c₁ c₂ J : ℝ} {P : Scale ρ} {u₁ : Fin (j+1)}
    {F G : Perm (Fin n) → Paths n j → ℝ≥0∞} {p₀ : Vec Space n}

open Tide (miss target trace)
open Fen (shortage)


theorem bound (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hρ : 0 < ρ) (J : ℝ) :
    ∃ ζ A u c δ : ℝ, 0 < ζ ∧ J ≤ A ∧ 4 ≤ A ∧ 0 < u ∧ 0 < c ∧ 0 < δ ∧
    ∀ᶠ P : Scale ρ in dilute ρ, ∀ q : ℕ, 1 ≤ q → q*P.ratio ≤ δ →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (n m : ℕ) (O : Fin m → Space) (b : ℝ),
        Cape.Band P.d P.T ε L n → 0 < m → 0 < b → b ≤ 2*(A/√P.d) → P.d*b^3 ≤ ζ →
        Separated L (A/√P.d) O → (∀ i, ball (O i) (A/√P.d) ⊆ cell L) →
        trace hv hL P.hot (miss (n:=n) L (A/√P.d) b (target m u P.d) O q) ≤
          fac (-(c*(P.d/P.T)*target m u P.d)) * Surf.Z v L P.T n := by
  obtain ⟨B₁,H₁,hB₁,hH₁,hret⟩ := Returns.bound hv hi
  obtain ⟨B₂,H₂,C,hB₂,_,hC,hpop⟩ := Marsh.outer hv hi
  obtain ⟨B₃,H₃,hB₃,_,hmob⟩ := Quay.bound hv hi
  obtain ⟨A,B,α,δ,hJ,hA,hB,hα,hi',hδ,hl⟩ :=
    Cape.bound hv hi he he' hρ (max (max J H₁) (max H₂ H₃))
  obtain ⟨⟨hJ',h₁⟩,h₂,h₃⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp hJ
  have ha := one_pos.trans_le hA
  have hb := one_pos.trans_le hB
  let x := 1/(96*B)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx₀ : 6*x ≤ 1/(16*B) := le_of_eq (by unfold x;ring)
  let D := (2*C*A^3+1)/x
  have hD : 0 ≤ D := by unfold D; positivity
  have hc : 2*C*A^3+1 ≤ D*x := (div_le_iff₀ hx).mp le_rfl
  obtain ⟨d₀,ζ,hd₀,hζ,hp⟩ := hret A (x/(4*A^3)) h₁ (by positivity)
  obtain ⟨η,hη,_,hmv⟩ := hmob A A x h₃ ha hx hx'
  refine ⟨ζ,A,x/2,α/8,δ,hζ,hJ',hH₁.trans h₁,by positivity,by positivity,hδ,?_⟩
  filter_upwards [hl,funds ρ hi hα hx D,cheap ρ hB₁,cheap ρ hB₂,cheap ρ hB₃,
    (Channel.small_d ρ).eventually (ge_mem_nhds hd₀),(Channel.small_u ρ).eventually
      (ge_mem_nhds hη)] with P hl' hw ht₁ ht₂ ht₃ hd' hu q hq hq'
  have hd := P.pos
  have ht := P.hot
  have hs : ((0+1:ℕ):ℝ)*(1/P.T)*P.d ≤ η := by
    simpa [Channel.Scale.ratio,Channel.Scale.time,mul_comm] using hu
  filter_upwards [hl' q hq hq',hp P.d P.T hd hd' ht₁.1 ht₁.2 P.lo,
    hpop P.d P.T hd ht₂.1 ht₂.2 P.lo,hmv P.d P.T hd ht₃.1 ht₃.2 P.lo]
    with L hl₀ hp' hpop' hmv' hL n m O b hn hm hbb hbb' hz hO ho
  obtain ⟨hw₁,hw₂⟩ := hw m hm
  have hn' := hn.1.1.2.1
  refine finish hv hL P hi ha hO hbb' hD hx hi' hw₂
    (hp' n m O b hn' hm hbb hz hO) ?_
  exact tail hv hL P hi ha hO hq hD hx hx' hα hi' hx₀ hc hw₁
    (hl₀ hL n m O hn hm hO ho) (hmv' hL ht n m 0 O hn' hO hs)
    (hpop' n m _ O hn' (by rw [div_mul_cancel₀ _ (by positivity)];exact h₂) hO)

end Bulk.Firth
