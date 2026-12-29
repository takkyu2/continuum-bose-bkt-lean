module

public import Bulk.TernChoice
public import Bulk.NarrowsProfit

/-! # Uniform offer to insert an extra long cycle in every eligible ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tern
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

open Brook (zed)
open Sound (seamRate)
variable {c₀ z₀ w₀ τ η₀ : ℝ}

open Channel (Scale dilute)
open Gulf (Ready Small premium amount)
open Sound (seamRate)
variable {P : Scale ρ} {J w₁ w₂ Z₀ : ℝ}

open Channel (twice)
open Narrows (slope Interior)

def Offer (hv : IsRepulsive v) (P : Scale ρ) (ε A B α : ℝ) (q : ℕ) :=
  ∃ l : ℕ, q < l+1 ∧ ∀ᶠ L : ℝ in atTop,
    ∀ (hL : 0 < L) (n : ℕ), Interior P.d P.T ε L (n+1) → slope v L P.T n ≤ P.peak (strength v) →
      ∀ᶠ j : ℕ in atTop, ∀ o : Space, ball o (A/√P.d) ⊆ cell L →
        Gulf.Credit (mesh hv hL P.hot (twice j)) q l (4*strength v*P.ratio*q)
          (slope v L P.T n - 2*(α*P.ratio)) (B*√P.d) (fraction L (A/√P.d) o)

lemma span (hK : 1 ≤ K) (hu : P.ratio ≤ 1) :
    ∃ k : ℕ, K ≤ (k+1:ℕ)*P.ratio ∧ (k+1:ℕ)*P.ratio ≤ 2*K := by
  have hh := P.ratio_pos
  let k := ⌊K/P.ratio⌋₊
  have he : K/P.ratio < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hf : (k:ℝ) ≤ K/P.ratio := Nat.floor_le (by have := one_pos.trans_le hK;positivity)
  refine ⟨k,?_,?_⟩
  · rw [Nat.cast_add_one];exact ((div_lt_iff₀ hh).mp he).le
  · rw [Nat.cast_add_one];linarith [(le_div_iff₀ hh).mp hf]

lemma supply (hv : IsRepulsive v) (hg : Guard v C H)
    (ch : Chosen P C H (strength v) K A B D M δ α)
    (hk : K ≤ (k+1:ℕ)*P.ratio) (hk' : (k+1:ℕ)*P.ratio ≤ 2*K)
    (hq : q ≤ k+1) (hq' : q*P.ratio ≤ δ) (hp : Narrows.High v P hv ε premium (k+1) q) :
    Offer hv P ε A B α q := by
  obtain ⟨i,hi,hh⟩ := ch
  obtain ⟨n,hn⟩ : ∃ n, n+1 = 2*2^i := ⟨2*2^i-1,by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, l+1 = (n+1)*(k+1) := ⟨(n+1)*(k+1)-1,by rw [Nat.sub_add_cancel (by
    rw [Nat.succ_mul];omega)]⟩
  refine ⟨l,?_,?_⟩
  · rw [hl,Nat.succ_mul]
    have hn' : 0 < n*(k+1) := Nat.mul_pos (by omega) (by omega)
    omega
  filter_upwards [hp,Current.turns_bound P.hot P.pos P.lo q,
    eventually_gt_atTop (2*√(2*((k+1:ℕ):ℝ)*(1/P.T)))] with L h₁ hc h₂ hL a ha hx
  have hr := hh _ _ hk hk' hq' _ hx
  rw [← hn] at hr
  filter_upwards [h₁ hL a ha] with j hj o ho
  have he := hj _ (Fjord.mass_budget hv hL P.hot q k (twice j))
  intro p Y
  exact hr.credit hv hL P.hot hg hi hn hl h₂ ho hc he Y

theorem offer (hv : IsRepulsive v) (hi : 0 < strength v)
    (he : 0 < ε) (he' : ε < 1) (hρ : 0 < ρ) (J : ℝ) :
    ∃ A B α δ : ℝ, J ≤ A ∧ 1 ≤ A ∧ 1 ≤ B ∧ 0 < α ∧ α ≤ strength v ∧ 0 < δ ∧
      ∀ᶠ P : Scale ρ in dilute ρ, ∀ q : ℕ, 1 ≤ q → q*P.ratio ≤ δ →
        Offer hv P ε A B α q := by
  obtain ⟨K,δ,hK,hδ,h⟩ := Narrows.profit hv hi he he' hρ Gulf.premium_pos
  obtain ⟨C,H,hg⟩ := Inward.guard hv
  obtain ⟨A,B,D,M,γ,α,hA,p⟩ := constants hi hg.radius hK J
  refine ⟨A,B,α,min (min γ δ) 1,hA,p.radius,p.coefficient,p.tilt,p.left,
    lt_min (lt_min p.short hδ) one_pos,?_⟩
  filter_upwards [p.choose hg.pos ρ,h,(Channel.small_u ρ).eventually
    (ge_mem_nhds zero_lt_one)] with P ch hh hu q hq hs
  obtain ⟨k,hk,hk'⟩ := span hK hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have hq' : q ≤ k+1 := Nat.cast_le.mp ((mul_le_mul_iff_left₀ P.ratio_pos).mp
    (h₂.trans (hK.trans hk)))
  exact supply hv hg ch hk hk' hq' (le_min_iff.mp h₁).1
    (hh (k+1) q hk hk' hq hq' (le_min_iff.mp h₁).2)

end Bulk.Tern
