module

public import Bulk.SandflatObs

/-! # Extracting first moments from the canonical exponential bounds -/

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

open Lagoon (mean phys_meas)
open Pond (mass)
open Cove

lemma mean_one (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    mean L (fun P : Vec Space n => symHeat v L (1/T) P P) = Surf.Z v L T n := by
  simpa only [one_mul,mean] using Reef.stop_branch hv hL hT n 1

lemma unpermute (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (F : Vec Space n → ℝ≥0∞) :
    Tide.trace hv hL hT (fun _ => F) = mass v L (1/T) F := by
  simp only [Tide.trace,mass,← mul_sum,Half.heat_bose hv hL (one_div_pos.mpr hT)]

lemma extract (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ha : 0 < A)
    {F : Vec Space n → ℝ} (hf : Measurable F) (hp : ∀ P, 0 ≤ F P) (hx : 0 ≤ x)
    (hc : mass v L (1/T) (fun P => fac (A*F P)) ≤ fac (A*x) * Surf.Z v L T n) :
    mass v L (1/T) (fun P => ENNReal.ofReal (F P)) ≤ ENNReal.ofReal x * Surf.Z v L T n := by
  let W (P : Vec Space n) := symHeat v L (1/T) P P
  let J (P : Vec Space n) := fac (A*(F P-x))*W P
  have hw : Measurable W := phys_meas hv hL (one_div_pos.mpr hT) measurable_id measurable_id
  have hh : Measurable J := (fac_meas.comp (measurable_const.mul (hf.sub measurable_const))).mul hw
  have hm : mean L W = Surf.Z v L T n := mean_one hv hL hT n
  have hJ : mean L J ≤ mean L W := by
    apply (ENNReal.mul_le_mul_iff_right (fac_pos (A*x)).ne' (fac_fin _)).mp
    rw [hm,← Current.mean_const L _ hh]
    refine le_trans (le_of_eq ?_) hc
    unfold mass
    congr 1
    funext P
    unfold J W
    rw [← mul_assoc,fac_mul,show A*x+A*(F P-x)=A*F P by ring]
  rw [← hm]
  exact Reed.upper ha hf hp hx hw hh (fun _ => le_rfl) (by rw [hm];exact ENNReal.ofReal_ne_top) hJ

lemma one (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (ha : 0 < A) (hx : 0 ≤ x)
    (hc : Reed.moment v L T A (Fen.shortage L R b (fun _ : Fin 1 => o)) n ≤
      fac (A*x)*Surf.Z v L T n) :
    mass v L (1/T) (fun P : Vec Space n => ENNReal.ofReal (missing L R b o P)) ≤
      ENNReal.ofReal x * Surf.Z v L T n := by
  refine extract hv hL hT ha (missing_meas _ _ _ _ _) (missing_nn _ _ _ _) hx ?_
  rw [Fen.moment_eq'] at hc
  simpa only [Fen.shortage,Fen.population,Fen.capacity,Fin.sum_univ_one,missing] using hc

lemma combine (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hc : ∀ i, mass v L (1/T) (fun P : Vec Space n => ENNReal.ofReal (missing L R b (O i) P)) ≤
      ENNReal.ofReal x * Surf.Z v L T n) :
    Tide.trace hv hL hT (fun _ => penalty L R b O (n:=n)) ≤
      ENNReal.ofReal (m*x) * Surf.Z v L T n := by
  have he : mass v L (1/T) (penalty L R b O (n:=n)) =
      ∑ i, mass v L (1/T) (fun P : Vec Space n => ENNReal.ofReal (missing L R b (O i) P)) := by
    have hm (i : Fin m) : Measurable fun P : Vec Space n =>
        ENNReal.ofReal (missing L R b (O i) P) * symHeat v L (1/T) P P :=
      (missing_meas _ _ _ _ _).ennreal_ofReal.mul (phys_meas hv hL (one_div_pos.mpr hT)
        measurable_id measurable_id)
    simp only [mass,mean,penalty,sum_mul,lintegral_finsetSum _ (fun i _ => hm i),mul_sum]
  rw [unpermute,he]
  refine (sum_le_sum fun i _ => hc i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg m),ENNReal.ofReal_natCast,mul_assoc]

end Bulk.Sandflat
