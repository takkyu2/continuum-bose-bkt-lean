module

public import Bulk.MarinaSupply

/-! # The sharp short-cycle bound supplies all required lengths at once -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marina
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Sail (path trail)
open Deck (flag)
open Fairway (returns escapes)
open Surfside (Spaced Frame)
open Breakers (Z)
open Cove (Vec)
open Classical
variable {σ : Perm ι} {w₀ i₀ : ι} {f : ι → κ} {J J' I₀ : Finset (Fin n)}
    {G : Model (Leg j)} {γ ξ χ ζ : ℝ}

variable {F₀ : Vec Space n → ℝ≥0∞} {w : Fin (j+1)} {l₀ : Fin n}
open Surfside (pivot reward Within)
open Porch (slice)

def Band (d T ε L : ℝ) (n : ℕ) :=
  d*L^3 ≤ 2*n ∧ (n:ℝ) ≤ d*L^3 ∧ (critical*(√T)^3+35*ε*d)*L^3 ≤ n

lemma fewer (he : 0 < ε) (hn : Band d T ε L n) :
    (critical*(√T)^3+ε*d)*L^3+34*(ε*n) ≤ n := by
  linarith only [hn.2.2,mul_le_mul_of_nonneg_left hn.2.1 he.le]

lemma low (hx : 0 < x) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-x*L^3) ≤ 1/4 := by
  have h := ((tendsto_pow_atTop (α:=ℝ) (by decide : (3:ℕ) ≠ 0)).const_mul_atTop hx)
  filter_upwards [h.eventually (eventually_ge_atTop (Real.log 4))] with L hL
  rw [neg_mul,Real.exp_neg,one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
    ((Real.log_le_iff_le_exp (by norm_num)).mp hL)

lemma surplus (hv : IsRepulsive v) (hi : 0 < strength v) (he : 0 < ε) (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d T : ℝ} {k : ℕ}, 0 < d → 0 < T → critical*(√T)^3 ≤ d →
      d*strength v^3 ≤ δ → 1 ≤ k → k*(d*(1/T)) ≤ K →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (hT : 0 < T) (n : ℕ), Band d T ε L n →
      ∀ᶠ j in atTop, Supply (mesh hv hL hT j) ε k n := by
  obtain ⟨δ,hδ,h⟩ := Shore.global_bound he (show 0 ≤ 16*strength v*K by positivity) one_pos
  refine ⟨δ,hδ,fun {d T k} hd hT hc hd' hk hk' => ?_⟩
  have h₁ : 4*(3+1)*(d*strength v/T)*k ≤ 16*strength v*K + Real.log k := by
    have hh := Real.log_nonneg (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
    rw [div_eq_mul_one_div]
    linarith only [hh,mul_le_mul_of_nonneg_left hk' (show 0 ≤ 16*strength v by positivity)]
  obtain ⟨L₀,_,hs⟩ := h v d T k hv hi hd hT hc hd' h₁
  filter_upwards [eventually_ge_atTop L₀,low (show 0 < (1*ε/2)*(d*strength v/T)*d
    by positivity)] with L hL hl
  intro hL' hT' n hn
  refine supply hv hL' hT' he (fewer he hn) ?_
  rw [Shore.whole]
  refine (hs L n hL hn.2.1).trans (le_trans ?_ hl)
  exact le_of_eq (congrArg Real.exp (by ring))

end Bulk.Marina
