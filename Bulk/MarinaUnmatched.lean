module

public import Bulk.MarinaPairs

/-! # Charging the unmatched labels to actual returns -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Marina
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

open Sail (path trail)
open Deck (flag)
open Fairway (returns escapes)
open Surfside (Spaced Frame)
open Breakers (Z)
open Cove (Vec)
open Classical
variable {σ : Perm ι} {w₀ i₀ : ι} {f : ι → κ} {J J' I₀ : Finset (Fin n)}
    {G : Model (Leg j)} {γ ξ χ ζ : ℝ}

open Wire (mark mark_and mark_imp mark_nn mark_union mark_or mark_true mark_false)
variable {J₀ U₀ : Finset ι} {τ : ι → ι}

lemma remember (G : Model (Leg j)) (P : Paths k j → Space → ℝ≥0∞)
    (h : k < (orbit σ i₀).card) (X : ι → Leg j) :
    P (Fairway.take k σ i₀ X) (X (path σ i₀ k) 0) ≤ Fairway.lift G P σ i₀ X := by
  rw [Fairway.lift,ite_eq_left h]
  exact le_mul_of_one_le_left' ((fac_zero.symm.le).trans
    (fac_le.mpr (Fairway.due_nn ..)))

omit [Fintype κ] [DecidableEq κ] in
lemma jumps_le (G : Model (Leg j)) (hl : ∀ i ∈ U₀, k < (orbit σ i).card)
    (hf : ∀ i w, f i = f w → torusNorm L (X w 0-X i 0) < s) :
    ENNReal.ofReal (∑ i ∈ U₀, jumps σ k f i) ≤ returns G L s k σ X := by
  unfold jumps
  rw [sum_comm,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => mark_nn _)]
  refine sum_le_sum fun r hr => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mark_nn _)]
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset (subset_univ U₀))
  refine le_trans ?_ (remember G (Fairway.near (k:=r) L s)
    ((Nat.succ_le_of_lt (mem_range.mp hr)).trans_lt (hl i hi)) X)
  by_cases he : f i = f (path σ i (r+1))
  · have hx := hf _ _ he
    simp only [mark_true he,ENNReal.ofReal_one,Fairway.near,Fairway.take,Fin.val_zero,
      Sail.zero,Lagoon.disk,Shoal.Inside,ite_eq_left hx,le_refl]
  rw [mark_false he,ENNReal.ofReal_zero];exact zero_le

omit [DecidableEq κ] in
lemma uncovered (hA : 1 ≤ A) (hl : ∀ i ∈ U₀, k < (orbit σ i).card)
    (hc : ∀ i ∈ U₀, ∀ w ∈ U₀, ¬(Apart σ k i w ∧ f i = f w)) :
    A*U₀.card ≤ (Fintype.card κ:ℝ)*A^2 + 2 * ∑ i ∈ U₀, jumps σ k f i := by
  have h := (near_pairs U₀ f A).trans (add_le_add le_rfl (maximal hl hc))
  linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) U₀.card)]

omit [DecidableEq κ] in
lemma choose (G : Model (Leg j)) (hA : 1 ≤ A) (hl : ∀ i ∈ J₀, k < (orbit σ i).card)
    (hf : ∀ i w, f i = f w → torusNorm L (X w 0-X i 0) < s)
    (hc : (Fintype.card κ:ℝ)*A^2 ≤ B) :
    ∃ S ⊆ J₀, ∃ τ : ι → ι, (∀ i ∈ S, τ i ∈ J₀) ∧ Set.InjOn τ ↑S ∧
      (∀ i ∈ S, Apart σ k i (τ i) ∧ f i = f (τ i)) ∧
      ENNReal.ofReal A * J₀.card ≤
        ENNReal.ofReal (2*A) * S.card + ENNReal.ofReal B + 2 * returns G L s k σ X := by
  obtain ⟨S,U,τ,hτ⟩ := greedy J₀ (fun i w => Apart σ k i w ∧ f i = f w)
    (fun i w h => h.1.2.2.1)
  refine ⟨S,hτ.src,τ,hτ.dst,hτ.inj,hτ.use,?_⟩
  have hu (i) (hi : i ∈ U) := hl i (hτ.left hi)
  have h : A*J₀.card ≤ 2*A*S.card + B + 2 * ∑ i ∈ U, jumps σ k f i := by
    rw [hτ.count]
    push_cast
    linarith only [uncovered hA hu hτ.stop,hc]
  have ha := one_pos.trans_le hA
  have hb : 0 ≤ B := le_trans (by positivity) hc
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by positivity) (by
      apply mul_nonneg (by norm_num);exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mark_nn _),
    ENNReal.ofReal_add (by positivity) hb,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (q:=∑ i ∈ U, jumps σ k f i) (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_right (jumps_le G hu hf) _))

end Bulk.Marina
