module

public import Bulk.LobbyGrid

/-! # Convergence to the integral of the symmetrized interacting kernel -/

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


lemma limit (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Tendsto (fun j => Foyer.opened v L (Porch.tick T j) (cutoff hv hL) n j)
      atTop (𝓝 (cut L n (Half.heat hv hL (one_div_pos.mpr hT) n).1)) := by
  have ht := one_div_pos.mpr hT
  simp_rw [grid hv hL hT]
  unfold cut
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun π _ =>
    tendsto_finsetSum _ fun i _ => ?_)
    (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)))
  refine Anchor.twice_dct (V:=pheat L (1/T) 0 ^ n)
    (fun j => arm_meas π i (wrap_meas (mesh_meas hv hL _ _ j) L)) ?_
    (ENNReal.pow_ne_top (pheat_ne_top hL ht 0)) ?_
  · intro j P z
    exact (tsum_le_tsum fun _ => mesh_bound hv hL ht n j _ _).trans
      (wrap_free hL ht P (replace π i P z))
  exact fun P z => wrap_lim hL ht (mesh_bound hv hL ht n) (limit_steps hv hL ht)
    P (replace π i P z)

lemma symm (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin n) :
    (∑ π, arm L π i (Half.heat hv hL ht n).1) =
      ∫⁻ P, ∫⁻ z, symHeat v L t P (Function.update P i z)
        ∂Half.box L ∂Measure.pi fun _ => Half.box L := by
  let A₀ := (Half.heat hv hL ht n).1
  have hm (π : Perm (Fin n)) := arm_meas π i (Half.heat hv hL ht n).2
  unfold arm
  rw [← lintegral_finsetSum _ fun π _ => (hm π).lintegral_prod_right']
  refine lintegral_congr fun P => ?_
  have hh (π : Perm (Fin n)) : Measurable (fun z => A₀ P (replace π i P z)) :=
    (hm π).comp measurable_prodMk_left
  rw [← lintegral_finsetSum _ fun π _ => hh π]
  exact lintegral_congr fun z => Half.heat_bose hv hL ht P (Function.update P i z)

end Bulk.Lobby
