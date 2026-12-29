module

public import Bulk.SwaleMark

/-! # Interchanging a canonical sum and a nonnegative insertion integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Swale
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds
open Half hiding fraction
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


open Unfold
open BoseGas2D.Gas.LoopBounds (blocks blockKernel blockNext)
open Inshore (gas mesh)
open Fairway (kernel width)
open Strait (paid)
open Deck (flag)
open Classical
variable {G : Model (Leg j)} {P Q : Leg j} {X' : ι → Leg j} {Y' : Paths n j}
    {x' y' z' : Space} {f g' : Space → ℝ≥0∞}

open Anchor (apply₂)
open Canal (bridge)
variable {W W' : Paths (k+1) j → Space → ℝ≥0∞} {K₀ : Space → Space → ℝ≥0∞}

open Shoal (Inside)
open Lagoon (disk)
open Inward (duration)
open Metric (ball)
variable {ρ B₀ : ℝ}

open ChannelLoop (Source)
open Fjord (door gate size)
open Inward (duration_pos Guard potential potential_meas phase)
open Canal (chain)
open BoseGas2D.Gas.LoopBounds (lintegral_blocks lintegral_pi_succ lintegral_pi_zero)
variable {hm : Measurable (Function.uncurry W)} {F : Leg a → ℝ≥0∞}

open Sound (fraction localSource cross base)
open Shore (dens)
open BoseGas2D.Gas (pairSum_comp)
open BoseGas2D.Gas.LoopBounds (links_blocks)
variable {Z : Paths (l+1) j} {Y₀ : Paths p j} {γ e a₀ : ℝ}

open Strait (Lawful Root view charge)
open Shore (dens_meas)
variable {f₀ g₀ : Leg j → ℝ} {F₀ U₀ : Obs (Leg j)} {τ σ₀ : ℝ}
    {π₀ : Perm ι} {W₀ : Finset ι}

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {P₀ : S → Obs (Leg j)}

def average (μ : Measure S) (P : S → Obs (Leg j)) : Obs (Leg j) :=
  fun ι _ _ π X => ∫⁻ Z, P Z ι π X ∂μ

def Joint (P : S → Obs (Leg j)) :=
  ∀ n (π : Perm (Fin n)), Measurable fun u : S × Paths n j => P u.1 _ π u.2

def cell (G : Model (Leg j)) (P : S → Obs (Leg j)) (π : Perm (Fin n)) (Z : S) :=
  ∫⁻ X, dens G.M G.E π X * P Z _ π X ∂Measure.pi fun _ => G.μ

lemma inner_meas (G : Model (Leg j)) (hP : Joint P₀) (π : Perm (Fin n)) :
    Measurable fun u : S × Paths n j => dens G.M G.E π u.2 * P₀ u.1 _ π u.2 :=
  ((dens_meas G.links G.pair π).comp measurable_snd).mul (hP n π)

lemma cell_meas (G : Model (Leg j)) (hP : Joint P₀) (π : Perm (Fin n)) :
    Measurable (cell G P₀ π) := (inner_meas G hP π).lintegral_prod_right'

lemma part_meas (G : Model (Leg j)) (hP : Joint P₀) (n : ℕ) :
    Measurable fun Z => part G n (P₀ Z _) :=
  measurable_const.mul (measurable_fun_sum _ fun π _ => cell_meas G hP π)

lemma part_ave (G : Model (Leg j)) (hP : Joint P₀) (n : ℕ) :
    part G n (average μ P₀ _) = ∫⁻ Z, part G n (P₀ Z _) ∂μ := by
  have hm (π : Perm (Fin n)) (_ : π ∈ univ) := cell_meas G hP π
  unfold part
  erw [lintegral_const_mul _ (measurable_fun_sum _ hm),lintegral_finsetSum _ hm]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  unfold cell
  rw [lintegral_lintegral_swap (inner_meas G hP π).aemeasurable]
  exact lintegral_congr fun X => (lintegral_const_mul _ ((hP n π).comp
    (measurable_id.prodMk (measurable_const (a:=X))))).symm

lemma total_ave (G : Model (Leg j)) (hP : Joint P₀) (N : ℕ) :
    total G N (average μ P₀) = ∫⁻ Z, total G N (P₀ Z) ∂μ := by
  simp only [total,part_ave G hP]
  exact (lintegral_finsetSum _ fun n _ => part_meas G hP n).symm

end Bulk.Swale
