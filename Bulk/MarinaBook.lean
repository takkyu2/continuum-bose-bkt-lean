module

public import Bulk.MarinaGain

/-! # A deterministic contact inequality with two error terms -/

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

variable {F₀ : Vec Space n → ℝ≥0∞} {w : Fin (j+1)} {l₀ : Fin n}
open Surfside (pivot reward Within)
open Porch (slice)

lemma scalar {A P E X R B N S M : ℝ≥0∞} (hn : N ≤ M+B)
    (hm : A*M ≤ 2*A*S+A*E+2*R) (hs : P*S ≤ X + P*E) :
    (A*P)*N ≤ (2*A*X + 3*(A*P)*E) + (A*P)*B + 2*P*R := by
  calc
    _ ≤ P*(A*M) + (A*P)*B := (mul_le_mul_right hn (A*P)).trans_eq (by ring)
    _ ≤ 2*A*(P*S)+(A*P)*E+(A*P)*B+2*P*R :=
      (add_le_add (mul_le_mul_right hm P) le_rfl).trans_eq (by ring)
    _ ≤ _ := (add_le_add (add_le_add (add_le_add (mul_le_mul_right hs (2*A))
      le_rfl) le_rfl) le_rfl).trans_eq (by ring)

def headCount (k : ℕ) (π : Perm (Fin n)) (_ : Paths n a) := ((active π k).card:ℝ≥0∞)

lemma charge (ha : a+1 = 2*(j+1)) (fr : Frame v C R L h d b δ j) (hi : 0 < strength v)
    (he : 0 < ε) (hA : 0 ≤ A) (hH : 0 < H) (hr : R ≤ √(duration h a))
    (hd : 0 < d) (hc : critical ≤ d*(√(duration h a))^3)
    (hn : d*L^3 ≤ 2*n) (hl : H*√(duration h a) ≤ L)
    (hs : 1 ≤ size ε * H^3) (hk : 1 ≤ k)
    (π : Perm (Fin n)) (Y : Paths n a)
    (hf : ∃ J, Fit L (2*b) (A*√(duration h a)) (pivot ha) π Y J ∧ (Jᶜ.card:ℝ≥0∞) ≤ U) :
    let G := gas fr.good fr.box fr.step a
    let P := ENNReal.ofReal (factor v C δ A H ε (duration h j))
    let B := ENNReal.ofReal (size ε*H^3)
    let X := check ha v L h (Kernel.cutoff fr.good fr.box) k π Y
    (B*P)*headCount k π Y ≤
      (2*B*X + 3*(B*P)*ENNReal.ofReal (ε*n)) + (B*P)*U +
      2*P*returns G L (H*√(duration h a)) k π Y := by
  intro G P B X
  obtain ⟨J,hj,hj'⟩ := hf
  let S := active π k ∩ J
  have ht : S ⊆ J := inter_subset_right
  have hj₀ (i) (hi : i ∈ S) : k < (orbit π i).card := mem_active.mp (mem_inter.mp hi).1
  obtain ⟨D,hD,τ,hτ,hτ',hm,hc'⟩ :=
    spatial G he hd hH (duration_pos fr.step a) hc hn hl hs hj₀ Y
  have hh := match_gain ha fr hi he hA hH hr hj (hD.trans ht)
    (fun i hi => ht (hτ i hi)) hτ' hm hk
  refine scalar ?_ hc' hh
  have h : active π k ⊆ S ∪ Jᶜ := by
    intro i hi
    by_cases hw : i ∈ J
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hw⟩)
    exact mem_union_right _ (mem_compl.mpr hw)
  have hu := (card_le_card h).trans (card_union_le _ _)
  exact (show headCount k π Y ≤ (S.card:ℝ≥0∞)+Jᶜ.card by
    unfold headCount;exact_mod_cast hu).trans (add_le_add le_rfl hj')

end Bulk.Marina
