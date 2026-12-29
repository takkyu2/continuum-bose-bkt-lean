module

public import Bulk.MarinaMatch

/-! # Same-box pairs among the unmatched labels -/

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

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] in
lemma near_pairs (U : Finset ι) (f : ι → κ) (A : ℝ) :
    2*A*U.card ≤ (Fintype.card κ:ℝ)*A^2 + ∑ i ∈ U, ∑ w ∈ U, mark (f i = f w) := by
  let g (u : κ) := ∑ i ∈ U, mark (f i = u)
  have hs : ∑ u, g u = (U.card:ℝ) := by
    unfold g;rw [sum_comm];simp [Wire.mark]
  have he : ∑ u, (g u)^2 = ∑ i ∈ U, ∑ w ∈ U, mark (f i = f w) := by
    simp only [g,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    simp [Wire.mark,eq_comm]
  have h : ∑ u, 2*A*g u ≤ ∑ u : κ, (A^2+(g u)^2) :=
    sum_le_sum fun u _ => by nlinarith [sq_nonneg (A-g u)]
  rw [← mul_sum,sum_add_distrib,hs,he,sum_const,card_univ,nsmul_eq_mul] at h
  exact h

def jumps (σ : Perm ι) (k : ℕ) (f : ι → κ) (i : ι) :=
  ∑ r ∈ range k, mark (f i = f (path σ i (r+1)))

def edge (σ : Perm ι) (k : ℕ) (f : ι → κ) (i w : ι) :=
  mark (w ∈ trail σ k i ∧ f i = f w)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma edge_le (σ : Perm ι) (k : ℕ) (f : ι → κ) (U : Finset ι) (i : ι) :
    ∑ w ∈ U, edge σ k f i w ≤ jumps σ k f i := by
  let v (r : ℕ) := path σ i (r+1)
  have h (w : ι) : edge σ k f i w ≤ ∑ r ∈ range k, mark (v r = w ∧ f i = f (v r)) := by
    refine mark_union _ ?_
    rintro ⟨hw,hf⟩
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    exact ⟨_,hr,rfl,hf⟩
  refine (sum_le_sum fun w _ => h w).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  simp_rw [mark_and]
  rw [← sum_mul]
  refine mul_le_of_le_one_left (mark_nn _) ?_
  by_cases h' : v r ∈ U
  · rw [sum_eq_single_of_mem (v r) h' (fun i _ hi => mark_false (Ne.symm hi)),mark_true rfl]
  rw [sum_eq_zero (fun i hi => mark_false (ne_of_mem_of_not_mem hi h').symm)]
  exact zero_le_one

omit [Fintype κ] [DecidableEq κ] in
lemma maximal (hl : ∀ i ∈ U₀, k < (orbit σ i).card)
    (hc : ∀ i ∈ U₀, ∀ w ∈ U₀, ¬(Apart σ k i w ∧ f i = f w)) :
    ∑ i ∈ U₀, ∑ w ∈ U₀, mark (f i = f w) ≤
      U₀.card + 2 * ∑ i ∈ U₀, jumps σ k f i := by
  have ht (i) (hi : i ∈ U₀) (w) (hw : w ∈ U₀) :
      mark (f i = f w) ≤ mark (i=w) + (edge σ k f i w + edge σ k f w i) := by
    refine (mark_imp ?_).trans ((mark_or _ _).trans (add_le_add le_rfl (mark_or _ _)))
    intro hf
    by_cases he : i = w
    · exact Or.inl he
    by_cases h : w ∈ trail σ k i
    · exact Or.inr (Or.inl ⟨h,hf⟩)
    refine Or.inr (Or.inr ⟨?_,hf.symm⟩)
    exact of_not_not fun h' => hc i hi w hw ⟨⟨hl i hi,hl w hw,he,h,h'⟩,hf⟩
  refine (sum_le_sum fun i hi => sum_le_sum (ht i hi)).trans ?_
  simp only [sum_add_distrib]
  have he : ∑ i ∈ U₀, ∑ w ∈ U₀, mark (i=w) = (U₀.card:ℝ) := by
    have h (i) (hi : i ∈ U₀) : ∑ w ∈ U₀, mark (i=w) = 1 := by
      rw [sum_eq_single_of_mem i hi (fun j _ hj => mark_false hj.symm),mark_true rfl]
    rw [sum_congr rfl h];simp
  rw [he,sum_comm (f:=fun i w => edge σ k f w i),two_mul]
  exact add_le_add le_rfl (add_le_add (sum_le_sum fun i _ => edge_le _ _ _ _ i)
    (sum_le_sum fun i _ => edge_le _ _ _ _ i))

end Bulk.Marina
