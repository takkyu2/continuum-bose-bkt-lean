module

public import Bulk.FairwayDiag

/-! # Summing the endpoint permutations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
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


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

open Inward (duration)
open BoseGas2D.Gas.LoopBounds (blocks blockNext)
open Inlet Cut Unfold

lemma price (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (p : ℕ)
    (hK : Measurable (Function.uncurry D₀)) (hU : Budget L D₀ U) :
    sumPay L p D₀ (wrap L (lifted v L (1/T))) ≤
      2 * U * ((1+p:ℕ):ℝ≥0∞) * Surf.Z v L T (1+p) := by
  have hb := one_div_pos.mpr hT
  have hj := Keel.diag_meas hv hL hb (1+p)
  have hfact : (p ! : ℝ≥0∞)⁻¹ * ((1+p) ! : ℝ≥0∞) = ((1+p:ℕ):ℝ≥0∞) := by
    rw [add_comm 1 p,Nat.factorial_succ,Nat.cast_mul,mul_left_comm,ENNReal.inv_mul_cancel
      (by exact_mod_cast p.factorial_ne_zero) (by simp),mul_one]
  have hd := diag_bound hK hU hj
  unfold Keel.diag at hd
  rw [Reef.diag hv hL hT] at hd
  unfold sumPay
  refine (mul_le_mul_right (le_trans ?_ hd) _).trans_eq (by
    rw [mul_left_comm,← mul_assoc ((p ! : ℝ≥0∞)⁻¹),hfact,← mul_assoc])
  have hw : Measurable (Function.uncurry (wrap (n:=1+p) L (lifted v L (1/T)))) :=
    (Half.heat hv hL hb _).2
  let F (τ : Perm (Fin (1+p))) (P : Vec Space 1) (Q : Vec Space (1+p)) :=
    bind D₀ P Q * wrap L (lifted v L (1/T)) Q (Harbor.ends P Q ∘ τ)
  have hm (τ) : Measurable (Function.uncurry (F τ)) := by
    exact (bind_meas hK _).mul (apply₂ hw measurable_snd (dest_meas τ))
  have hi (τ) : Measurable (fun P => ∫⁻ Q, F τ P Q ∂Measure.pi fun _ => box L) :=
    (hm τ).lintegral_prod_right'
  change (∑ τ : Perm (Fin (1+p)), ∫⁻ P, ∫⁻ Q, F τ P Q ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => box L) ≤ _
  rw [← lintegral_finsetSum _ (fun τ _ => hi τ)]
  refine lintegral_mono fun P => ?_
  have hp (τ) : Measurable (F τ P) := apply₂ (F:=F τ) (hm τ) (measurable_const (a:=P)) measurable_id
  rw [← lintegral_finsetSum _ (fun τ _ => hp τ)]
  refine lintegral_mono fun Q => ?_
  unfold F
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  change (∑ τ : Perm (Fin (1+p)), (Half.heat hv hL hb (1+p)).1 Q (Harbor.ends P Q ∘ τ)) ≤ _
  rw [Half.heat_bose]
  simpa only [one_mul,Keel.diag] using Pond.sym_trade hv hL hb (one_mul 1) Q (Harbor.ends P Q)

end Bulk.Fairway
