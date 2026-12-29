module

public import Bulk.AnchorBits

/-! # Returning bounded observables of labels and first positions to the physical kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Quay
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

def sample (hv : IsRepulsive v) (hL : 0 < L) (T : ℝ) (n j : ℕ)
    (F : Perm (Fin n) → Paths n j → ℝ≥0∞) :=
  Anchor.grid v L ((1/T)/(j+1)) (cutoff hv hL) n j F

lemma full_eq (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (ρ : Perm (Fin n)) (Y : Paths n j) :
    Harbor.full v L h l ρ Y = Harbor.gas v L h l Y (Harbor.head Y ∘ ρ) := by
  unfold Harbor.full Shore.dens Harbor.gas Harbor.product links
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  rw [blockKernel_eq_arc];rfl

def lift (F : Perm (Fin n) → Vec Space n → ℝ≥0∞) (ρ : Perm (Fin n)) (Y : Paths n j) :=
  F ρ (Harbor.head Y)

lemma eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Vec Space n → ℝ≥0∞} (hf : ∀ ρ, Measurable (F ρ)) (j : ℕ) :
    sample hv hL T n j (lift F) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ ρ, Pairs L ρ (Inlet.tag (F ρ) (wrap L (meshMap hv hL (1/T) n j))) := by
  unfold sample Anchor.grid lift
  have hm (ρ : Perm (Fin n)) : Measurable (fun Y : Paths n j => F ρ (Harbor.head Y) *
      Harbor.full v L ((1/T)/(j+1)) (cutoff hv hL) ρ Y) :=
    ((hf ρ).comp (head_meas n j)).mul (Harbor.full_meas hv.measurable _ _ _ _ ρ)
  rw [lintegral_finsetSum _ (fun ρ _ => hm ρ)]
  refine congrArg (_ * ·) (sum_congr rfl fun ρ _ => ?_)
  simp_rw [full_eq]
  exact cross hv.measurable hL (by positivity) _ j (hf ρ) (G:=fun P => P ∘ ρ) (by fun_prop)

lemma physical (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → Vec Space n → ℝ≥0∞} (hf : ∀ ρ, Measurable (F ρ))
    (hu : ∀ ρ P, F ρ P ≤ 1) :
    Tendsto (fun j => sample hv hL T n j (lift F)) atTop (𝓝 (Tide.trace hv hL hT F)) := by
  have ht := one_div_pos.mpr hT
  simp_rw [eq hv hL hT hf]
  unfold Tide.trace Lagoon.mean
  have hm (ρ : Perm (Fin n)) : Measurable (fun P => F ρ P * (Half.heat hv hL ht n).1 P (P ∘ ρ)) :=
    (hf ρ).mul (apply₂ (Half.heat hv hL ht n).2 measurable_id
      (show Measurable (fun P : Vec Space n => P ∘ ρ) by fun_prop))
  rw [lintegral_finsetSum _ (fun ρ _ => hm ρ)]
  refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun ρ _ => ?_)
    (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)))
  refine pairs_lim (K:=pheat L (1/T) 0 ^ n) (B:=Inlet.tag (F ρ) (wrap L (lifted v L (1/T))))
    hL ρ (fun j => tag_meas (hf ρ) (wrap_meas (mesh_meas hv hL _ _ j) L))
    (fun j P Q => (mul_le_of_le_one_left' (hu ρ P)).trans ?_)
    (ENNReal.pow_ne_top (pheat_ne_top hL ht 0))
    fun P Q => ENNReal.Tendsto.const_mul (wrap_lim hL ht (mesh_bound hv hL ht n)
      (limit_steps hv hL ht) P Q) (Or.inr ((hu ρ P).trans_lt ENNReal.one_lt_top).ne)
  exact (ENNReal.tsum_le_tsum fun _ => mesh_bound hv hL ht n j _ _).trans (wrap_free hL ht P Q)

end Bulk.Quay
