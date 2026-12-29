module

public import Bulk.MarinaBook

/-! # The two losses can be paid from the surplus of long labels -/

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

lemma net {A P E X R B Z N : ℝ≥0∞}
    (ha : 0 < A) (ha' : A ≠ ∞) (hp : P ≠ ∞) (he : E ≠ ∞) (hz : Z ≠ ∞)
    (hn : 17*E*Z ≤ N) (hb : B ≤ 4*E*Z) (hr : R ≤ 4*A*E*Z)
    (ht : (A*P)*N ≤ (2*A*X + 3*(A*P)*E*Z) + (A*P)*B + 2*P*R) :
    P*E*Z ≤ X := by
  have hu := ((mul_le_mul_right hn (A*P)).trans ht).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_right hb _)) (mul_le_mul_right hr _))
  apply (ENNReal.mul_le_mul_iff_right
    (show (2:ℝ≥0∞)*A ≠ 0 by positivity) (by finiteness)).mp
  apply (ENNReal.add_le_add_iff_right (show 15*A*P*E*Z ≠ ∞ by finiteness)).mp
  exact (show _ = (A*P)*(17*E*Z) by ring).le.trans (hu.trans_eq (by ring))

lemma averaged (G : Model (Leg j)) (k : ℕ)
    {X R B : Perm (Fin n) → Paths n j → ℝ≥0∞} {A P E : ℝ≥0∞}
    (ha : 0 < A) (ha' : A ≠ ∞) (hp : P ≠ ∞) (he : E ≠ ∞) (hz : Z G n ≠ ∞)
    (hx : ∀ π, Measurable (X π)) (hf : ∀ π, Measurable (B π))
    (hn : 17*E*Z G n ≤ part G n (headCount k))
    (hb : part G n B ≤ 4*E*Z G n) (hr : part G n R ≤ 4*A*E*Z G n)
    (ht : ∀ π Y, (A*P)*headCount k π Y ≤
      (2*A*X π Y + 3*(A*P)*E) + (A*P)*B π Y + 2*P*R π Y) :
    P*E*Z G n ≤ part G n X := by
  refine net ha ha' hp he hz hn hb hr ?_
  rw [part_mul G n _ (by finiteness),part_mul G n X (by finiteness),
    ← Breakers.constant G n (by finiteness),part_mul G n B (by finiteness),
    part_mul G n R (by finiteness)]
  erw [← part_add G n _ _ (fun π => measurable_const.mul (hx π)),
    ← part_add G n _ _ (fun π => (measurable_const.mul (hx π)).add measurable_const),
    ← part_add G n _ _ (fun π => ((measurable_const.mul (hx π)).add measurable_const).add
      (measurable_const.mul (hf π)))]
  exact part_mono G ht

def Supply (G : Model (Leg j)) (ε : ℝ) (k n : ℕ) :=
  17*ENNReal.ofReal (ε*n)*Z G n ≤ part G n (headCount k)

theorem conditional (ha : a+1 = 2*(j+1)) (fr : Frame v C R L h d b δ a) (hi : 0 < strength v)
    (he : 0 < ε) (hA : 0 ≤ A) (hH : 0 < H) (hr : R ≤ √(duration h a))
    (hd : 0 < d) (hc : critical ≤ d*(√(duration h a))^3)
    (hn : d*L^3 ≤ 2*n) (hl : H*√(duration h a) ≤ L)
    (hs : 1 ≤ size ε * H^3) (hk : 1 ≤ k) :
    let G := gas fr.good fr.box fr.step a
    let P := ENNReal.ofReal (factor v C δ A H ε (duration h j))
    let B := ENNReal.ofReal (size ε*H^3)
    let E := ENNReal.ofReal (ε*n)
    Z G n ≠ ∞ → Supply G ε k n →
    Clean G L (2*b) (A*√(duration h a)) ε (pivot ha) n →
    part G n (returns G L (H*√(duration h a)) k) ≤ 4*B*E*Z G n →
    P*E*Z G n ≤ part G n (check ha v L h (Kernel.cutoff fr.good fr.box) k) := by
  intro G P B E hz h₀ h₁ h₂
  obtain ⟨F,hf,hc',hp⟩ := h₁
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat] at hp
  exact averaged G k (P:=P) (A:=B) (E:=E)
    (ENNReal.ofReal_pos.mpr (one_pos.trans_le hs)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hz (check_meas ha fr.good.measurable _ _ _ _) hf h₀ hp h₂
    fun π Y => charge ha (fr.half ha) hi he hA hH hr hd hc hn hl hs hk π Y (hc' π Y)

end Bulk.Marina
