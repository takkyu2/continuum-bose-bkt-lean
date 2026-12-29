module

public import Bulk.SwaleAbsorb

/-! # Retaining the upper end of the truncated particle sum -/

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

variable {u₀ : ℕ → ℝ} {f₁ : Fin m → Leg j → ℝ} {a₁ b₁ : ℝ}

def suffix (G : Model (Leg j)) (n k : ℕ) (F : Obs (Leg j)) :=
  ∑ i ∈ range k, part G (n+1+i) (F _)

lemma split_sum (G : Model (Leg j)) (n k : ℕ) (F : Obs (Leg j)) :
    total G (n+k) F = total G n F + suffix G n k F := by
  unfold total suffix
  rw [show n+k+1 = n+1+k by omega,sum_range_add]

lemma cut (hm : 0 < m) {W Z : ℝ≥0∞} (hf : U ≠ ∞) (hs : V ≤ U+Z)
    (he : m*U ≤ ENNReal.ofReal ((m:ℝ)/2)*(V+W)) :
    U ≤ Z + W := by
  have hh := ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ) < (m:ℝ)/2)
  have h₂ : U+U ≤ V+W := by
    apply (ENNReal.mul_le_mul_iff_right hh.ne' ENNReal.ofReal_ne_top).mp
    rw [mul_add,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
      add_halves,ENNReal.ofReal_natCast]
    exact he
  apply (ENNReal.add_le_add_iff_left hf).mp
  rw [← add_assoc]
  exact h₂.trans (add_le_add hs le_rfl)

lemma tilt_le (ha : 0 ≤ a₁) (hf : ∀ z, 0 ≤ f₀ z) (u : ℕ → ℝ) (q : ℕ)
    (π : Perm (Fin n)) (X : Paths n j) :
    tilt u q a₁ f₀ _ π X ≤ plain u _ π X :=
  fac_le.mpr (sub_le_self _ (mul_nonneg ha (tally_nn hf q π X)))

theorem window (h : ∀ i, Gulf.Credit G q l x τ B (f₁ i))
    (hB : 0 < B) (ha : 0 < a₁) (hm : 0 < m) (hs : 8*B ≤ m*a₁)
    (hl : q < l+1) (hf : ∀ i, Measurable (f₁ i)) (h₀ : ∀ i z, 0 ≤ f₁ i z)
    (h₁ : ∀ z, ∑ i, f₁ i z ≤ 1) (hn : N ≤ n)
    (hp : ∀ Z : Paths (l+1) j, price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z)))
    (hu : ∀ n i : ℕ, i < q → u₀ (i+1+n) ≤ u₀ n + x)
    (hv : ∀ n : ℕ, (τ+a₁)*(l+1:ℕ) + u₀ n ≤ u₀ (l+1+n))
    (hfin : total G (n+(l+1)) (plain u₀) ≠ ∞) :
    part G N (tilt u₀ q a₁ (fun P => ∑ i, f₁ i P) _) ≤
      suffix G n (l+1) (plain u₀) +
      fac (-cutoff a₁ B m)*total G (n+(l+1)) (plain u₀) := by
  let f := fun P => ∑ i, f₁ i P
  let F := tilt u₀ q a₁ f
  have hmf : Measurable f := measurable_fun_sum _ fun i _ => hf i
  have hnf (P) : 0 ≤ f P := sum_nonneg fun i _ => h₀ i P
  have hF := tilt_admissible hmf h₁ ha.le hu hv
  have he := (family h hB.le hF hl hf h₀ (show l+1 ≤ n+(l+1) by omega) hp).trans
    (half G u₀ q _ hB ha hs hmf hnf)
  rw [Nat.add_sub_cancel] at he
  have hf' : total G n F ≠ ∞ := ne_top_of_le_ne_top hfin
    ((total_mono (fun _ _ π X => tilt_le ha.le hnf u₀ q π X)).trans
      (grow G _ (by omega : n ≤ n+(l+1))))
  refine le_trans (single_le_sum (f:=fun i => part G i (F _)) (fun _ _ => zero_le)
    (mem_range.mpr (show N < n+1 by omega))) (cut hm hf' ?_ he)
  rw [split_sum]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => part_mono G fun π X => tilt_le ha.le hnf _ _ π X)

end Bulk.Swale
