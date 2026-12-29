module

public import Bulk.GulfFee

/-! # A marked cycle with the complete short-cycle cost -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gulf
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

lemma weighed (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (q : ℕ)
    (hl : l = m*(k+1)) (Z : Paths l j) :
    let G := gas hv hL hh j
    let X := blocks hl Z
    (ref hv hL hh j q k R s o).law m X ≤
      links G.M (finRotate l) Z *
        fac (-(∑ i, (pairSum G.E (X i) + fee G q (field G (X i))))) := by
  intro G X
  let U i := pairSum G.E (X i) + fee G q (field G (X i))
  let A i := blockKernel G.M (X i) (X (finRotate m i))
  have hf : ∏ i, A i = links G.M (finRotate l) Z := links_blocks G.M hl Z
  rw [← hf,← Depot.prod_fac]
  rw [← prod_mul_distrib]
  unfold ChannelLoop.Source.law links
  refine prod_le_prod fun i _ => ?_
  change chain (hop L h) (X (finRotate m i) 0 0) (X i) * gate L R s o (paid G q (k+1))
    (X i) (X (finRotate m i) 0 0) ≤ A i * fac (-U i)
  rw [arrival]
  refine mul_le_mul_right ((Fjord.gate_before ..).trans_eq ?_) _
  unfold paid U
  rw [neg_add,sub_eq_add_neg]

def integrand (G : Model (Leg j)) (q : ℕ) (x : ℝ) (f : Leg j → ℝ) (Y : Paths p j)
    (Z : Paths (l+1) j) :=
  dens G.M G.E (finRotate (l+1)) Z * ENNReal.ofReal (f (Z 0)) *
    fac (-(fee G q (field G Z) * Real.exp x) - amt (field G Z) Y)

def output (G : Model (Leg j)) (q l : ℕ) (x : ℝ) (f : Leg j → ℝ) (Y : Paths p j) :=
  ∫⁻ Z, integrand (l:=l) G q x f Y Z ∂Measure.pi fun _ => G.μ

def loss (G : Model (Leg j)) (Y : Paths p j) (X : Fin m → Paths k j) :=
  pairSum (cross G) X + ∑ i, cross G (X i) Y

lemma point (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : Lagoon.turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hR : 0 < R) (hs : s ≤ R/4)
    (hl : l+1 = (n+1)*(k+1)) (Z : Paths (l+1) j) (Y : Paths p j)
    (hx : 0 ≤ x) (he : (Real.exp x-1)*((k+1:ℕ)*(2*d*(duration h j*strength v))) ≤ 1) :
    let G := gas hv hL hh j
    let X := blocks hl Z
    (ref hv hL hh j q k R s o).law (n+1) X * fac (-loss G Y X) ≤
      fac (n+1:ℕ) * integrand G q x (fraction L R o) Y Z := by
  intro G X
  by_cases hz : (ref hv hL hh j q k R s o).law (n+1) X = 0
  · rw [hz,zero_mul];exact zero_le
  rw [integrand,root hv hL hh hR hs hl Z hz,ENNReal.ofReal_one,mul_one]
  refine (mul_le_mul_left (weighed hv hL hh q hl Z) _).trans ?_
  change links G.M _ Z * fac _ * fac _ ≤ fac _ * (links G.M _ Z * fac _ * fac _)
  rw [mul_assoc,fac_mul,mul_assoc (links ..),fac_mul,mul_left_comm (fac _),fac_mul]
  refine mul_le_mul_right (fac_le.mpr ?_) _
  have hu : pairSum G.E Z =
      (∑ i, pairSum G.E (X i)) + pairSum (cross G) X := internal hv hL hh hl Z
  have ha : amt (field G Z) Y = ∑ i, cross G (X i) Y := joined hl G Z Y
  have hf : fee G q (field G Z) * Real.exp x ≤ ∑ i, fee G q (field G (X i)) + (n+1:ℕ) :=
    adjusted hv hL hh hd hc hl Z hx he
  change -(∑ i, (pairSum G.E (X i) + fee G q (field G (X i)))) + -loss G Y X ≤ _
  rw [sum_add_distrib,hu,ha,loss]
  linarith only [hf]

lemma complete (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (hd : 0 < d)
    (hc : Lagoon.turns L (duration h j) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hR : 0 < R) (hs : s ≤ R/4) (hl : l+1 = (n+1)*(k+1)) (Y : Paths p j)
    (hx : 0 ≤ x) (he : (Real.exp x-1)*((k+1:ℕ)*(2*d*(duration h j*strength v))) ≤ 1) :
    let G := gas hv hL hh j
    (∫⁻ X, (ref hv hL hh j q k R s o).law (n+1) X * fac (-loss G Y X)
      ∂Measure.pi fun _ => base L (k+1) j) ≤
      fac (n+1:ℕ) * output G q l x (fraction L R o) Y := by
  intro G
  unfold base output
  rw [lintegral_blocks hl,← lintegral_const_mul' _ _ (fac_fin _)]
  exact lintegral_mono fun Z => point hv hL hh hd hc hR hs hl Z Y hx he

end Bulk.Gulf
