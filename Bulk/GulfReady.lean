module

public import Bulk.GulfCredit

/-! # Using the lower bound for the confined even trace -/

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

open Brook (zed)
open Sound (seamRate)
variable {c₀ z₀ w₀ τ η₀ : ℝ}

def premium := Real.exp 7 / Fjord.share

lemma premium_pos : 0 < premium := div_pos (Real.exp_pos _) Fjord.share_pos

def amount (x : ℝ) (k : ℕ) := premium * Real.exp (-(x*k))

lemma amount_pos (x : ℝ) (k : ℕ) : 0 < amount x k := mul_pos premium_pos (Real.exp_pos _)

lemma factor (x : ℝ) (k : ℕ) :
    ENNReal.ofReal (Fjord.share*amount x k) = fac (7-x*k) := by
  unfold amount premium fac
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc,mul_div_cancel₀ _ Fjord.share_pos.ne']

lemma power (x : ℝ) (k : ℕ) : (fac x)^k = fac (k*x) := by
  rw [fac,fac,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]

lemma enough (hm : m = 2*r) (hl : l = m*k) (hd : (x-τ)*k ≤ 2)
    (hB : Real.exp (-(m:ℝ)) ≤ B)
    (hf : (ENNReal.ofReal (Fjord.share*amount x k))^(2*r) ≤ V) :
    fac (3*m) ≤ ENNReal.ofReal B * fac (τ*l) * V := by
  refine le_trans ?_ (mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal hB) _)
    hf)
  change _ ≤ fac _ * fac _ * _
  rw [factor,← hm,power,fac_mul,fac_mul,fac_le,hl,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

structure Ready (C H d β R D M B I x τ a₀ : ℝ) (k m : ℕ) : Prop where
  pos : 0 < d
  wide : 1/d ≤ k*β
  cutoff : 0 ≤ D
  bound : Small C H R (D*√(k*β)) β I (Cabin.crest (1/d)) M B k m
  height : (64*R^3)*Cabin.crest (1/d) ≤ M
  gained : 1 ≤ M*(Fjord.share*amount a₀ k)^4
  tail : Canal.rate D ≤ amount a₀ k/2
  delay : (a₀-τ)*k ≤ 2
  decay : Real.exp (-(m:ℝ)) ≤ B
  tilt : 0 ≤ x
  short : (Real.exp x-1)*(k*(2*d*(β*I))) ≤ 1

lemma Ready.credit (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hg : Guard v C H) (h₀ : Ready C H d (1/T) R D M B (strength v) x τ a₀ (k+1) (n+1))
    (hr : 6 ≤ 2^i) (hn : n+1 = 2*2^i) (hk : l+1 = (n+1)*(k+1))
    (hl : 2*√(2*((k+1:ℕ):ℝ)*(1/T)) < L)
    (ho : ball o R ⊆ cell L) (hc : Lagoon.turns L (1/T) q 0 0 ≤ ENNReal.ofReal (2*d))
    (hm : Narrows.target premium a₀ (k+1) ≤
      Fjord.mass L ((1/T)/(j+1)) (mesh hv hL hT j) q k) :
    Credit (mesh hv hL hT j) q l x τ B (fraction L R o) := by
  let h := (1/T)/((j:ℝ)+1)
  have hh : 0 < h := by unfold h;positivity
  have he : duration h j = 1/T := Inshore.mesh_time hT j
  let G := gas hv hL hh j
  let W := paid G q (k+1)
  let s := D*√(((k+1:ℕ):ℝ)*duration h j)
  let A := ref hv hL hh j q k R s o
  have hw := Strait.paid_le G q (k+1)
  have hs : Fjord.Sym L W := Fjord.paid_sym hv hL hh q k j
  have hW := Strait.paid_meas G q (k+1)
  have hd := h₀.pos
  have hR := h₀.bound.rad
  have ht : 2*√(1/d) < L := by
    refine lt_of_le_of_lt ?_ hl
    gcongr
    exact h₀.wide.trans (by rw [mul_assoc];linarith [show 0 ≤ ((k+1:ℕ):ℝ)*(1/T) by positivity])
  have hu := Fjord.ceiling hL hR hT (one_div_pos.mpr hd) ht h₀.wide hW hw hs s o
  have hb : ENNReal.ofReal (Fjord.share*amount a₀ (k+1))*size R ≤ Mooring.sumAll A.mat :=
    Fjord.total_low hL hh h₀.cutoff hW hw hs hR ho (by rw [he];exact h₀.bound.inside)
      (amount_pos _ _) h₀.tail hm
  have hm' := h₀.bound.pos
  have hz : Mooring.Control A.mat (ENNReal.ofReal M) (ENNReal.ofReal (Cabin.crest (1/d))) := by
    apply Mooring.control hu (Fjord.size_pos hR) hb
    · exact ENNReal.one_le_ofReal.mpr h₀.bound.constant
    · rw [size,← ENNReal.ofReal_mul (by positivity)];exact ENNReal.ofReal_le_ofReal h₀.height
    · rw [← ENNReal.ofReal_pow (mul_pos Fjord.share_pos (amount_pos ..)).le,
        ← ENNReal.ofReal_mul hm'.le]
      exact ENNReal.one_le_ofReal.mpr h₀.gained
  have hp : (ENNReal.ofReal (Fjord.share*amount a₀ (k+1)))^(2*2^i) ≤ zed A.mat (2^i) :=
    Mooring.floor hu.pad hu.sym (Fjord.size_pos hR) hu.volume hb i
  intro p Y
  refine insertion hv hL hh hd (by rw [he];exact hc) hg ?_ ?_ hr hn hz hk h₀.tilt ?_
    (enough hn hk h₀.delay h₀.decay hp) Y
  · unfold s;rw [he];exact h₀.bound
  · rw [he];exact hl
  · rw [he];exact h₀.short

end Bulk.Gulf
