module

public import Bulk.SwaleStrike

/-! # Gain in the long-cycle population for any admissible ensemble -/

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

lemma point (h : Gulf.Credit G q l x τ B f₀) (hB : 0 ≤ B) (F : Obs (Leg j))
    (π : Perm (Fin n)) (X : Paths n j) :
    F _ π X ≤ ENNReal.ofReal B *
      (seated F q f₀ _ π X + average (Measure.pi fun _ => G.μ) (strike G F q l x τ f₀) _ π X) := by
  obtain ⟨p,Y,he⟩ := selected q π X
  have hh := h Y
  rw [he,ENNReal.ofReal_mul hB] at hh
  refine le_trans (le_of_eq (mul_one _).symm) ((mul_le_mul_right hh (F _ π X)).trans ?_)
  rw [mul_add,mul_add,seated,mul_left_comm (F _ π X) (ENNReal.ofReal B)]
  apply add_le_add le_rfl
  rw [mul_assoc (ENNReal.ofReal B),mul_left_comm (F _ π X)]
  refine mul_le_mul_right ?_ _
  rw [← mul_assoc,Gulf.output]
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun Z => ?_)
  rw [Gulf.integrand,strike,due,he]
  exact le_of_eq (by ring)

lemma grow (G : Model (Leg j)) (F : Obs (Leg j)) (hN : n ≤ N) :
    total G n F ≤ total G N F :=
  sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hN))

theorem gain (h : Gulf.Credit G q l x τ B f₀) (hB : 0 ≤ B)
    (hF : Admissible F₀ q l x τ) (hl : q < l+1)
    (hf : Measurable f₀) (h₀ : ∀ z, 0 ≤ f₀ z) (hN : l+1 ≤ N)
    (hp : ∀ Z : Paths (l+1) j, price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z))) :
    total G (N-(l+1)) F₀ ≤ ENNReal.ofReal (2*B) * total G N (seated F₀ q f₀) := by
  let P := seated F₀ q f₀
  let W := average (Measure.pi fun _ => G.μ) (strike G F₀ q l x τ f₀)
  refine le_trans (b:=ENNReal.ofReal B * total G (N-(l+1))
    (fun ι _ _ π X => P ι π X + W ι π X)) ?_ ?_
  · rw [total_mul _ _ _ ENNReal.ofReal_ne_top]
    exact total_mono fun _ _ π X => point h hB F₀ π X
  rw [total_add _ _ P W (fun _ => (seated_legal hF.legal hf q).meas)]
  refine (mul_le_mul_right (add_le_add (grow G P (Nat.sub_le N _))
    (all G hF hl hf h₀ hN hp)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  unfold P
  ring

end Bulk.Swale
