module

public import Bulk.LobbyLimit

/-! # The removed link measures the actual zero-momentum occupation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lobby
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
open Quay
variable {π : Perm (Fin n)} {i : Fin n} {A₀ : Vec Space n → Vec Space n → ℝ≥0∞}


lemma uniform (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (i : Fin n) (P : Vec Space n) :
    (∫⁻ z, symHeat v L t P (Function.update P i z) ∂Half.box L) =
      Surf.V L * ∫⁻ Y, symHeat v L t P (Surf.mix {i} P Y)
        ∂Surf.law (Surf.flat L) (Fin n) := by
  letI := Surf.flat_prob hL
  have he (Y : Vec Space n) : Surf.mix {i} P Y = Function.update P i (Y i) := by
    funext w;by_cases hw : w = i <;> simp [Surf.mix,hw]
  have hu : Measurable (fun z => Function.update P i z) := by
    refine measurable_pi_iff.mpr fun w => ?_
    by_cases hw : w = i <;> simp [hw] <;> fun_prop
  have h₁ : Measurable (fun z => symHeat v L t P (Function.update P i z)) :=
    Anchor.apply₂ (measurable_symHeat hv hL ht) measurable_const hu
  have h₂ := (measurePreserving_eval (fun _ : Fin n => Surf.flat L) i).lintegral_comp h₁
  simp_rw [he]
  rw [h₂,Surf.flat,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel (Surf.V_ne hL) (Surf.V_fin _),one_mul]

lemma column (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (i : Fin n) :
    (n ! : ℝ≥0∞)⁻¹ * (∑ π, arm L π i (Half.heat hv hL (one_div_pos.mpr hT) n).1) =
      Surf.V L * Surf.coeff v L T n {i} := by
  rw [symm hv hL,Surf.coeff,cellVol,Unfold.restrict_cell_pi]
  simp_rw [uniform hv hL (one_div_pos.mpr hT)]
  rw [lintegral_const_mul' _ _ (Surf.V_fin L),mul_left_comm]

lemma occupation (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    cut L (n+1) (Half.heat hv hL (one_div_pos.mpr hT) (n+1)).1 =
      Surf.V L * (ENNReal.ofReal (spatialMoment v L T n 0) * Surf.Z v L T (n+1)) := by
  rw [cut,sum_comm,mul_sum]
  simp_rw [column hv hL hT]
  rw [← mul_sum,← Surf.singletons hv hL hT,Surf.coeff_empty hv hL hT]

end Bulk.Lobby
