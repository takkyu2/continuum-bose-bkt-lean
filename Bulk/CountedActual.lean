module

public import Bulk.CountedPay
public import Bulk.AvenuePhysical

/-! # Returning to the interacting continuum heat kernel -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Counted
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Tally
open BoseGas2D.Gas (orbit)
variable {x₀ y₀ U₀ w₀ : ℝ}
open Avenue
variable {X : ℝ}


lemma actual [Nonempty (Fin n)] (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {y : ℝ} (hh : Tune g p c s C A H ε q y)
    (hb : 0 < B) (hx : B ≤ X) (hl : B ≤ L) (hs : 10*B*((g:ℝ)^f) ≤ L)
    (ht : 45*B ≤ s*√(((k+1:ℕ):ℝ)*(1/T))) (hu : u ≤ B)
    (ha : 0 < α) (ha' : α ≤ 1) (hw : 0 < w₀)
    (hu₁ : w₀*α*n ≤ p*vol g f) (hn : 2 ≤ w₀^2*n*α)
    (he : Avenue.Available hv hL T B X r u H b D α (Road.packing (3*X) B*y) n c k)
    (hc : Feasible v C R L T r s A H b q D k) :
    ENNReal.ofReal (w₀^2/2*n) * Surf.Z v L T n ≤
      ENNReal.ofReal n * Tide.trace hv hL hT (n:=n) (fun π _ => giant (w₀^2/2*n) π) := by
  have hz := Quay.unit hv hL hT n
  have hg := Quay.physical hv hL hT (n:=n) (F:=fun π _ => giant (w₀^2/2*n) π)
    (fun _ => measurable_const) (fun π _ => giant_le _ π)
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul hz (Or.inr ENNReal.ofReal_ne_top))
    (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [Avenue.rare hb hx hl hs ha.le ha' hh.y_pos he,hc,
    hz.eventually (gt_mem_nhds (show Surf.Z v L T n < ∞ from ENNReal.ofReal_lt_top))]
    with j hj hq hj'
  refine Counted.step hv hL ha ha' hw hu₁ hn (ne_of_lt hj') ?_
  obtain ⟨a,ha''⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (k+1)*(j+1) ≠ 0 from by positivity)
  have ht' : 45*B ≤ s*√(duration (Porch.tick T j) a) := by
    rw [Cabin.total ha''.symm,Porch.tick_full];exact ht
  exact Walk.initial hv hL (hq a ha''.symm) hh.base hh.trials hh.pos hh.small (Avenue.sites hb hL hs ht')
    (by linarith) hu ha.le ha' hh.unit hh.pay hj

end Bulk.Counted
