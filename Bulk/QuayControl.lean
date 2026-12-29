module

public import Bulk.QuayGrid

/-! # Mass and comparison for local observables along a time grid -/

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

lemma unit (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    Tendsto (fun j => sample hv hL T n j (fun _ _ => 1)) atTop (𝓝 (Surf.Z v L T n)) := by
  have hu := physical (F:=fun (_ : Perm (Fin n)) _ => 1)
    hv hL hT (fun _ => measurable_const) (fun _ _ => le_rfl)
  have hz : Tide.trace hv hL hT (fun (_ : Perm (Fin n)) _ => 1) = Surf.Z v L T n := by
    unfold Tide.trace
    simp only [one_mul,Half.heat_bose hv hL (one_div_pos.mpr hT)]
    have he := Reef.stop_branch hv hL hT n 1
    simpa [Pond.mass,Lagoon.mean] using he
  rw [hz] at hu
  exact hu

lemma compare (hv : IsRepulsive v) (hL : 0 < L)
    {F G U : Perm (Fin n) → Paths n j → ℝ≥0∞}
    (hu : ∀ ρ, Measurable (U ρ)) (h : ∀ ρ Y, F ρ Y ≤ fac x * U ρ Y + G ρ Y) :
    sample hv hL T n j F ≤ fac x * sample hv hL T n j U + sample hv hL T n j G := by
  have hm : Measurable (fun Y : Paths n j =>
      ∑ ρ, U ρ Y * Harbor.full v L ((1/T)/(j+1)) (cutoff hv hL) ρ Y) :=
    Finset.measurable_sum _ fun ρ _ => (hu ρ).mul (Harbor.full_meas hv.measurable _ _ _ _ _)
  unfold sample Anchor.grid
  rw [mul_left_comm (fac x),← lintegral_const_mul _ hm,← mul_add,
    ← lintegral_add_left (hm.const_mul _)]
  refine mul_le_mul_right (lintegral_mono fun Y => ?_) _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_left (h ρ Y) _

lemma twice {Y : ℕ → ℝ≥0∞} (hy : Tendsto Y atTop (𝓝 K)) (hk : 0 < K) (hk' : K ≠ ∞) :
    ∀ᶠ j in atTop, Y j ≤ 2*K := by
  have he : K < 2*K := by
    conv_lhs => rw [← one_mul K]
    rw [ENNReal.mul_lt_mul_iff_left hk.ne' hk']
    norm_num
  exact (hy.eventually (gt_mem_nhds he)).mono fun _ h => le_of_lt h

end Bulk.Quay
