module

public import Bulk.SoundBead

/-! # Integrated interaction with fixed paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sound
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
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

lemma fraction_le (L R : ℝ) (o : Space) (P : Leg j) : fraction L R o P ≤ 1 := by
  refine (div_le_one (by positivity : (0:ℝ) < (j+1:ℕ))).mpr ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun u _ => ?_).trans_eq (by simp)
  unfold indicator;split <;>simp

lemma exposure (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hr : H ≤ R/4) (hs : s ≤ R/4) (hw : ∀ X y, W X y ≤ 1)
    (i : Fin (k+1)) (P : Leg j) :
    (∫⁻ X, (localSource L h R s o W hm).weightSum X *
      ENNReal.ofReal ((gas hv hL hh j).E (X i) P) ∂base L (k+1) j) ≤
        ENNReal.ofReal (duration h j * strength v * fraction L R o P) := by
  refine (Brook.along (ν:=base L (k+1) j) (L:=L) hv hh (Kernel.cutoff hv hL)
    (ChannelLoop.Source.weightSum_meas _) (measurable_pi_apply i) (Q:=fun _ => P)
    measurable_const).trans ?_
  refine (sum_le_sum fun w _ => mul_le_mul_right (bead_pair hv hg hL hh hr hs hw i w (P w)) _).trans_eq ?_
  have hi := strength_nn v
  rw [← mul_sum,← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ind_nn ..),
    ← ENNReal.ofReal_mul hi,← ENNReal.ofReal_mul hh.le]
  congr 1;unfold duration fraction;field_simp

def cross (G : Model (Leg j)) (X : Paths n j) (Y : Paths m j) :=
  ∑ i, ∑ w, G.E (X i) (Y w)

lemma cross_nn (G : Model (Leg j)) (X : Paths n j) (Y : Paths m j) : 0 ≤ cross G X Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => G.pos _ _

lemma cross_sym (G : Model (Leg j)) (X : Paths n j) (Y : Paths m j) :
    cross G X Y = cross G Y X := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => G.symm ..

lemma cross_meas (G : Model (Leg j)) (n m : ℕ) :
    Measurable (Function.uncurry (cross (n:=n) (m:=m) G)) := by
  unfold Function.uncurry cross
  refine measurable_fun_sum _ fun i _ => measurable_fun_sum _ fun w _ => ?_
  exact apply₂ G.pair (by fun_prop) (by fun_prop)

lemma sum_bill {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℝ≥0∞}
    (hD : Measurable D) (F : Fin n → Ω → ℝ)
    (hf : ∀ i, Measurable (F i)) (hn : ∀ i w, 0 ≤ F i w)
    (B : Fin n → ℝ) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ i, (∫⁻ w, D w * ENNReal.ofReal (F i w) ∂μ) ≤ ENNReal.ofReal (B i)) :
    (∫⁻ w, D w * ENNReal.ofReal (∑ i, F i w) ∂μ) ≤ ENNReal.ofReal (∑ i, B i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (s:=univ) (f:=fun i => F i _) (fun i _ => hn i _),mul_sum]
  erw [lintegral_finsetSum _ (fun i _ => hD.mul (hf i).ennreal_ofReal),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i)]
  exact sum_le_sum fun i _ => he i

lemma fixed (hv : IsRepulsive v) (hg : Guard v C H) (hL : 0 < L) (hh : 0 < h)
    (hr : H ≤ R/4) (hs : s ≤ R/4) (hw : ∀ X y, W X y ≤ 1) (Y : Paths n j) :
    (∫⁻ X, (localSource L h R s o W hm).weightSum X *
      ENNReal.ofReal (cross (gas hv hL hh j) X Y) ∂base L (k+1) j) ≤
        ENNReal.ofReal ((k+1:ℕ) * (duration h j * strength v * ∑ i, fraction L R o (Y i))) := by
  let G := gas hv hL hh j
  let D := localSource L h R s o W hm
  let B (i : Fin n) := duration h j * strength v * fraction L R o (Y i)
  have hb i : 0 ≤ B i := mul_nonneg (mul_nonneg (duration_pos hh _).le (strength_nn _))
    (fraction_nn ..)
  have hm' (i : Fin (k+1)) (w : Fin n) :
      Measurable fun X : Paths (k+1) j => G.E (X i) (Y w) :=
    apply₂ G.pair (measurable_pi_apply i) measurable_const
  refine (sum_bill D.weightSum_meas (fun i X => ∑ w, G.E (X i) (Y w))
    (fun i => measurable_fun_sum _ fun w _ => hm' i w)
    (fun _ _ => sum_nonneg fun _ _ => G.pos ..) (fun _ => ∑ i, B i)
    (fun _ => sum_nonneg fun i _ => hb i) (fun i => sum_bill D.weightSum_meas _
      (hm' i) (fun _ _ => G.pos ..) _ hb (fun w => exposure hv hg hL hh hr hs hw i _))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,B,mul_sum]

end Bulk.Sound
