module

public import Bulk.SwaleAverage

/-! # Comparing a marked label with an insertion and its short-cycle payment -/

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

def strike (G : Model (Leg j)) (F : Obs (Leg j)) (q l : ℕ)
    (x τ : ℝ) (f : Leg j → ℝ) (Z : Paths (l+1) j) : Obs (Leg j) :=
  fun ι _ _ π X => dens G.M G.E (finRotate (l+1)) Z *
    (ENNReal.ofReal (f (Z 0))*fac (τ*(l+1:ℕ))) * due G F (field G Z) q x ι π X

lemma joint (G : Model (Leg j)) (hF : Legal F₀) (hf : Measurable f₀)
    (q l : ℕ) (x τ : ℝ) : Joint (strike G F₀ q l x τ f₀) := by
  intro n π
  have h₁ := (dens_meas G.links G.pair (finRotate (l+1))).mul
    ((hf.comp (measurable_pi_apply 0)).ennreal_ofReal.mul_const (fac (τ*(l+1:ℕ))))
  have h₂ := ((Strait.fee_meas G q (Fin (l+1))).mul_const (Real.exp x)).neg
  exact (h₁.comp measurable_fst).mul (((hF.meas π).comp measurable_snd).mul (fac_meas.comp
    ((h₂.comp measurable_fst).sub ((tally_interaction G π q l).comp measurable_swap))))

lemma multiply (G : Model (Leg j)) (N : ℕ) (F : Obs (Leg j))
    (hF : ∀ n (π : Perm (Fin n)), Measurable (F _ π)) (u : ℝ≥0∞) :
    total G N (fun ι _ _ π X => u*F ι π X) = u*total G N F := by
  rw [total,total,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [part,part,mul_left_comm u,mul_sum univ _ u]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  erw [← lintegral_const_mul _ ((dens_meas G.links G.pair π).mul (hF n π))]
  exact lintegral_congr fun _ => mul_left_comm ..

lemma strike_le (G : Model (Leg j)) (hF : Admissible F₀ q l x τ) (hl : q < l+1)
    (Z : Paths (l+1) j) (f : Leg j → ℝ) (N : ℕ)
    (hp : price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z))) :
    total G N (strike G F₀ q l x τ f Z) ≤ dens G.M G.E (finRotate (l+1)) Z *
      total G N (view G (marked F₀ q f) 0 Z) := by
  have he (n) (π : Perm (Fin n)) : Measurable (due G F₀ (field G Z) q x _ π) :=
    (hF.legal.meas π).mul (fac_meas.comp
      (measurable_const.sub (tally_meas (field_meas G Z) _ _)))
  unfold strike
  rw [multiply _ _ _ he,mul_assoc]
  exact mul_le_mul_right ((mul_le_mul_right (repay G hF (field_meas G Z)
    (field_nn _ _) hp N) _).trans (add_long G hF hl Z f N)) _

lemma all (G : Model (Leg j)) (hF : Admissible F₀ q l x τ) (hl : q < l+1)
    (hf : Measurable f₀) (h₀ : ∀ z, 0 ≤ f₀ z) (hN : l+1 ≤ N)
    (hp : ∀ Z : Paths (l+1) j, price G q (field G Z) 0 ≤ ENNReal.ofReal (fee G q (field G Z))) :
    total G (N-(l+1)) (average (Measure.pi fun _ => G.μ) (strike G F₀ q l x τ f₀)) ≤
      total G N (seated F₀ q f₀) := by
  rw [total_ave _ (joint G hF.legal hf _ _ _ _),← book _ _ h₀,
    Strait.book_eq G (marked_law hF.legal hf q)]
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_range.mpr (show l < N by omega)))
  exact lintegral_mono fun Z => strike_le G hF hl Z _ _ (hp _)

end Bulk.Swale
