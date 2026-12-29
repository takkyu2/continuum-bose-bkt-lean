module

public import Bulk.BreakersBound

/-! # Choosing the endpoint layer and the short-loop cutoff -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Breakers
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

open Surfside
open Lagoon (turns)
variable {W : (i : ℕ) → Paths (i+1) j → ℝ≥0∞} {f : Leg j → ℝ≥0∞}

variable {J : Finset (Fin n)} {μ : Measure (Leg j)} {ξ γ : ℝ}

lemma choose (hC : 0 < C) (hδ : 0 < δ) (H : ℝ) (he : 0 < ε) :
    ∃ M ξ γ : ℝ, 0 < M ∧ 0 < ξ ∧ 0 < γ ∧
      ∀ {d β : ℝ} {q : ℕ}, q*(d*β) ≤ γ →
        Real.exp (1+M)*(4*ξ+residual C δ ξ d β q) + levy C δ ≤
          (1+M+1)*(2*portion H)*ε := by
  let a := 2*portion H*ε
  let M := levy C δ/a
  let ξ := a/(4*Real.exp (1+M))
  have ha : 0 < a := by have := portion_pos H;unfold a;positivity
  have hm : 0 < M := div_pos (levy_pos hC hδ) ha
  have hx : 0 < ξ := by unfold ξ;positivity
  have hw := width_pos hC hδ hx
  let γ := a/(Real.exp (1+M)*width C δ ξ)
  have hg : 0 < γ := by unfold γ;positivity
  refine ⟨M,ξ,γ,hm,hx,hg,?_⟩
  intro d β q hq
  have h₁ : Real.exp (1+M) * (4*ξ) = a := by unfold ξ;field_simp
  have h₂ : Real.exp (1+M) * residual C δ ξ d β q ≤ a := by
    unfold residual
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).mp hq
  have h₃ : M*a = levy C δ := div_mul_cancel₀ _ ha.ne'
  rw [mul_add,h₁,mul_assoc (1+M+1)]
  change a + _ + _ ≤ (1+M+1)*a
  linarith only [h₂,h₃]

lemma cancel (hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 < H) (hs : 0 < s)
    (hc : 0 ≤ c) (he : 0 < ε)
    (hr : Real.exp (1+M)*A+B ≤ (1+M+1)*H*ε)
    (hm : (ENNReal.ofReal (1+M+1) * ENNReal.ofReal (H*s)) * U ≤
      fac (1+M) * ENNReal.ofReal (A*(n*(s*c))) +
        ENNReal.ofReal (n*(B*s))*ENNReal.ofReal c) :
    U ≤ ENNReal.ofReal (ε*n) * ENNReal.ofReal c := by
  have hp : 0 < (1+M+1)*(H*s) := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.ofReal_mul (by positivity)]
  refine hm.trans ?_
  simp (disch:=positivity) only [fac,← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_right hr (show 0 ≤ (n:ℝ)*s*c by positivity)
  linarith only [this]

end Bulk.Breakers
