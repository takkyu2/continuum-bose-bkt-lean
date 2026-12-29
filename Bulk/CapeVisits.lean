module

public import Bulk.CapeRoom

/-! # Visits to a family of disjoint balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cape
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

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

open Swale (tilt suffix plain tally)
open Narrows (Interior slope)
open Channel (Scale dilute twice)
variable {P : Scale ρ} {X₀ Y₁ : ℕ → ℝ≥0∞} {h₀ γ₀ : ℝ}

open Cane (Separated)
open Sound (indicator)
open Spread (vol)
variable {Q₀ : Fin m → Space}

def region (L R : ℝ) (O : Fin m → Space) (p : Space) :=
  ∑ i, indicator L R (O i) p

def visits (L R : ℝ) (O : Fin m → Space) (P : Leg j) :=
  ∑ i, fraction L R (O i) P

lemma ind_meas (L R : ℝ) (o : Space) : Measurable (indicator L R o) :=
  Measurable.ite (measurableSet_lt ((Choice.measurable_torusNorm _).comp
    (measurable_id.sub measurable_const)) measurable_const) measurable_const measurable_const

lemma fraction_meas (L R : ℝ) (o : Space) (j : ℕ) : Measurable (fraction (j:=j) L R o) := by
  unfold fraction
  exact (measurable_fun_sum _ fun i _ => (ind_meas L R o).comp
    (measurable_pi_apply i)).div_const _

lemma visits_meas (L R : ℝ) (O : Fin m → Space) (j : ℕ) : Measurable (visits (j:=j) L R O) :=
  measurable_fun_sum _ fun _ _ => fraction_meas ..

lemma region_nn (L R : ℝ) (O : Fin m → Space) (p : Space) : 0 ≤ region L R O p :=
  sum_nonneg fun _ _ => Sound.ind_nn ..

lemma region_le (h : Separated L R O) (hR : 0 < R) (p : Space) : region L R O p ≤ 1 := by
  refine le_trans ?_ (Rush.through h hR p)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : Inside L R (O i) p
  · rw [indicator,Rush.indicator,ite_eq_left hi,ite_eq_left
      (Cane.inside_mono hi (by linarith))]
  rw [indicator,ite_eq_right hi]
  unfold Rush.indicator;split <;>simp

lemma mean (L R : ℝ) (O : Fin m → Space) (P : Leg j) :
    visits L R O P = (∑ u, region L R O (P u)) / (j+1:ℕ) := by
  unfold visits region fraction
  rw [← sum_div,sum_comm]

lemma visits_le (h : Separated L R O) (hR : 0 < R) (P : Leg j) : visits L R O P ≤ 1 := by
  rw [mean,div_le_one (by positivity)]
  exact (sum_le_sum fun i _ => region_le h hR (P i)).trans_eq (by simp)

lemma reserve (N m : ℕ) (a B : ℝ) (ha : 0 < a) :
    Swale.cutoff a B m ≤ a*(cap N m B-(N:ℝ)) := by
  rw [cap,Nat.cast_add,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha.le

lemma small (P : Scale ρ) (hα : 0 < α) (hB : 0 < B)
    (h₀ : 8*(B*√P.d) ≤ α*P.ratio)
    (h₁ : 8 ≤ α*P.ratio * Real.exp (Swale.cutoff (α*P.ratio) (B*√P.d) 1/2))
    (hm : 0 < m) :
    8*(B*√P.d) ≤ m*(α*P.ratio) ∧
    8 ≤ α*P.ratio * Real.exp (Swale.cutoff (α*P.ratio) (B*√P.d) m/2) := by
  have hx := P.ratio_pos
  have hd := P.pos
  have he : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨h₀.trans (le_mul_of_one_le_left (by positivity) he),h₁.trans ?_⟩
  unfold Swale.cutoff
  gcongr
  exact hm

end Bulk.Cape
