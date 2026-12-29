module

public import Bulk.BeaconPairs

/-! # The diagonal, the sampling factor and loss for missing cells -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}


def slope (X : Par) := (fraction X/8)^2 * X.α^2
def offset (X : Par) (n : ℕ) := n*X.α + (fraction X/8)^2 * (n*X.α)
def discard (R : Setting) := 16 * (R.b:ℝ)^6 * R.p * vol R.b R.k
def same (π : Perm (Fin n)) := Table.collisions π .univ

variable {R : Setting} {Z : ℝ≥0∞}

lemma weighted (ha : 0 ≤ X.α) (w : Perm (Fin n) → ℝ≥0∞) :
    ∑ π, w π * ENNReal.ofReal (pairCost X π) =
      ENNReal.ofReal (slope X) * ∑ π, w π * ENNReal.ofReal (same π) +
        ENNReal.ofReal (offset X n) * ∑ π, w π := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show pairCost X π = slope X * same π + offset X n by
    unfold pairCost slope same offset;ring,
    ENNReal.ofReal_add (mul_nonneg (by unfold slope;positivity) (show 0 ≤ same π from Table.collisions_nn _ _))
      (by unfold offset;positivity),ENNReal.ofReal_mul (by unfold slope;positivity)]
  ring

lemma Fits.ep (h : Fits X R H j) : 0 ≤ R.ε := by
  obtain ⟨l,a,p,q,K,hp,_,he⟩ := h.refined
  have hpos := hp.budget.ppos
  have := hp.budget.qpos
  refine le_trans ?_ he
  positivity

lemma Fits.loss (h : Fits X R H j) [NeZero X.N] {f : Data n X.N}
    (hp : (R.b:ℝ)^6 * (2*R.p) ≤ 1/2)
    (hr : ∀ V, ∑ π, f π (.flags V) ≤ Z * ENNReal.ofReal (R.p^V.card)) :
    lossSum R f ≤ Z * ENNReal.ofReal (discard R) := by
  have hb : 1 ≤ R.b := (by decide : 1 ≤ 24).trans (Braid.calibrated h.refined).bpos
  refine le_trans ?_ (mul_le_mul_right (toll_fee hb h.price.le hp R.k) Z)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have he : (U.image (embed X.N)).card = U.card :=
    Finset.card_image_of_injOn ((embed_inj h.complete.le).mono (Finset.mem_powerset.mp hU))
  rw [mul_left_comm Z]
  refine mul_le_mul_right ?_ _
  simpa only [he] using hr (U.image (embed X.N))

def Enough (X : Par) (R : Setting) (n : ℕ) (z y : ℝ) :=
  slope X * z + offset X n + cost X R + factor X R * discard R ≤ gain X R * y

end Bulk.Turn.Beacon
