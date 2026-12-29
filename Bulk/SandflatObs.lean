module

public import Bulk.SandflatNet

/-! # Transporting bounded observables of the permutation and one time slice -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sandflat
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

open Cove (Vec)
open Surfside (Spaced)
open Breakers (Z)
open Rush (rank num)
open Shoal (Inside)
variable {J J' : Finset (Fin n)} {A₀ α₀ χ ξ γ ζ : ℝ} {W : Vec Space n}

open Cove Cut Inlet Unfold
open Anchor (apply₂)
open Bay (limit_steps)

lemma bounded (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Vec Space n → ℝ≥0∞} (hf : ∀ ρ, Measurable (F ρ))
    (hu : ∀ ρ P, F ρ P ≤ U) (hU : U ≠ ∞) :
    Tendsto (fun j => part (mesh hv hL hT j) n (Quay.lift F)) atTop (𝓝 (Tide.trace hv hL hT F)) := by
  have ht := one_div_pos.mpr hT
  have he (j : ℕ) (π : Perm (Fin n)) : Measurable (Quay.lift (j:=j) F π) :=
    (hf π).comp (Anchor.head_meas n j)
  simp_rw [Inshore.sample hv hL hT (F:=Quay.lift F) (he _),Quay.eq hv hL hT hf]
  unfold Tide.trace Lagoon.mean
  have hm (ρ : Perm (Fin n)) : Measurable (fun P => F ρ P * (Half.heat hv hL ht n).1 P (P ∘ ρ)) :=
    (hf ρ).mul (apply₂ (Half.heat hv hL ht n).2 measurable_id
      (show Measurable (fun P : Vec Space n => P ∘ ρ) by fun_prop))
  rw [lintegral_finsetSum _ (fun ρ _ => hm ρ)]
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun ρ _ => ?_)
    (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)))
  refine pairs_lim (K:=U * pheat L (1/T) 0 ^ n) (B:=Inlet.tag (F ρ) (wrap L (lifted v L (1/T))))
    hL ρ (fun j => tag_meas (hf ρ) (wrap_meas (mesh_meas hv hL _ _ j) L))
    (fun j P Q => (mul_le_mul_left (hu ρ P) _).trans (mul_le_mul_right ?_ _))
    (ENNReal.mul_ne_top hU (ENNReal.pow_ne_top (pheat_ne_top hL ht 0)))
    fun P Q => ENNReal.Tendsto.const_mul (wrap_lim hL ht (mesh_bound hv hL ht n)
      (limit_steps hv hL ht) P Q) (Or.inr (ne_top_of_le_ne_top hU (hu ρ P)))
  exact (tsum_le_tsum fun _ => mesh_bound hv hL ht n j _ _).trans (wrap_free hL ht P Q)


lemma obs (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Vec Space n → ℝ≥0∞} (hf : ∀ ρ, Measurable (F ρ))
    (hu : ∀ ρ P, F ρ P ≤ U) (hU : U ≠ ∞) (ha : 0 < A)
    (hc : Tide.trace hv hL hT F ≤ ENNReal.ofReal A * Surf.Z v L T n) :
    ∀ᶠ j in atTop, part (mesh hv hL hT j) n (Quay.lift F) ≤
      ENNReal.ofReal (2*A) * Z (mesh hv hL hT j) n := by
  have hz : 0 < Surf.Z v L T n := ENNReal.ofReal_pos.mpr (Tag.partition_pos hv hL hT n)
  have hZ : Surf.Z v L T n ≠ ∞ := ENNReal.ofReal_ne_top
  have hh : ENNReal.ofReal A * Surf.Z v L T n < ENNReal.ofReal (2*A) * Surf.Z v L T n :=
    (ENNReal.mul_lt_mul_iff_left hz.ne' hZ).mpr (ENNReal.ofReal_lt_ofReal_iff
      (by positivity) |>.mpr (by linarith))
  have h₀ := bounded hv hL hT hf hu hU
  have h₁ := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (2*A)) (unit hv hL hT n)
    (Or.inr ENNReal.ofReal_ne_top)
  exact (h₀.eventually_lt h₁ (hc.trans_lt hh)).mono fun _ he => he.le

end Bulk.Sandflat
