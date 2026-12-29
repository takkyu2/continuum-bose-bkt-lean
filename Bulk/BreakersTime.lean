module

public import Bulk.BreakersRisk

/-! # Removing a small part of each time interval uniformly in the mesh -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Breakers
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


open Inward (duration phase duration_pos phase_nn phase_le)
open Canal (bridge pinned)
open Function (update)
variable {a₀ i₀ b₀ : Fin n} {P Q : Leg j} {F : Paths n j → ℝ≥0∞}

open Inward (Guard potential potential_meas swap)
open Cabin (cap crest crest_pos short_phase reach portion portion_pos)
open Inshore
variable {S S' : Finset ι} {P₀ P₁ P₂ : ι → Space} {x₀ x₁ x₂ : Space}

open Surfside
open Lagoon (turns)
variable {W : (i : ℕ) → Paths (i+1) j → ℝ≥0∞} {f : Leg j → ℝ≥0∞}

variable {J : Finset (Fin n)} {μ : Measure (Leg j)} {ξ γ : ℝ}

def width (C δ ξ : ℝ) := C*8 * (Packing.K * (1/(ξ^3*critical) + 64/δ))

lemma width_pos (hc : 0 < C) (hδ : 0 < δ) (hx : 0 < ξ) : 0 < width C δ ξ := by
  have := Packing.K_pos
  have := critical_pos
  unfold width;positivity

lemma wide (hd : 0 < d) (hb : 0 < b) (ht : 0 < β) (hC : 0 < C)
    (hδ : 0 < δ) (hx : 0 < ξ) (he : δ ≤ d*b^3) (hk : critical ≤ d*(√β)^3)
    (hs : ξ*√β ≤ √(1+t)) :
    C*crest (β/2) * Porch.limit b t ≤ width C δ ξ * crest β * d := by
  have hc := critical_pos
  have hp := Packing.K_pos
  have hh := crest_pos ht
  have h₁ : Inward.envelope t ≤ 1/(ξ^3*critical) * d := by
    have hu := (mul_pos hx (Real.sqrt_pos.mpr ht)).trans_le hs
    unfold Inward.envelope
    rw [one_div,inv_eq_one_div,one_div (ξ^3*critical),inv_mul_eq_div,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ξ^3)) ?_
    rw [show ξ^3*(d*(√β)^3) = d*(ξ*√β)^3 by ring]
    gcongr
  have h₂ : 64/b^3 ≤ 64/δ*d := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hδ]
    linarith
  have h₃ : Porch.limit b t ≤ Packing.K * ((1/(ξ^3*critical)+64/δ)*d) := by
    unfold Porch.limit;rw [add_mul];exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Cabin.half_crest ht) hC.le) h₃
    (Porch.limit_nn _ _ hb) (by positivity)).trans_eq ?_
  unfold width;ring

def toll (h ξ A : ℝ) (w : Fin (j+1)) :=
  (ξ * √(duration h j)) * Inward.root (gap h w) + A

lemma toll_nn (hh : 0 < h) (hx : 0 < ξ) (ha : 0 ≤ A) (w : Fin (j+1)) : 0 ≤ toll h ξ A w := by
  have := Inward.root_pos (gap_nn hh w)
  unfold toll;positivity

lemma early (hh : 0 < h) (ha : 0 ≤ A) {w : Fin (j+1)}
    (hw : √(1+gap h w) < ξ*√(duration h j)) : 1 ≤ toll h ξ A w := by
  refine le_trans ?_ (le_add_of_nonneg_right ha)
  rw [Inward.root,mul_one_div,one_le_div (by have := gap_nn hh w;positivity)]
  exact hw.le

lemma toll_sum (hh : 0 < h) (hf : h ≤ 1/2) (hx : 0 < ξ) (A : ℝ) (j : ℕ) :
    h * (∑ w : Fin (j+1), toll h ξ A w) ≤ (4*ξ+A) * duration h j := by
  have he : h * (∑ w : Fin (j+1), Inward.root (gap h w)) ≤ 4*√(duration h j) := by
    simpa [Inward.age,Inward.ago,Inward.left,gap] using
      Inward.phase_root hh (by linarith) 1 j
  rw [show (∑ w : Fin (j+1), toll h ξ A w) =
      ξ*√(duration h j)*(∑ w : Fin (j+1), Inward.root (gap h w)) + ((j+1:ℕ):ℝ)*A by
    simp only [toll,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin],
    mul_add,mul_left_comm h]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ξ*√(duration h j)))
    le_rfl).trans_eq ?_
  rw [show ξ*√(duration h j)*(4*√(duration h j)) = 4*ξ*(√(duration h j))^2 by ring,
    Real.sq_sqrt (duration_pos hh j).le]
  unfold duration;ring

end Bulk.Breakers
