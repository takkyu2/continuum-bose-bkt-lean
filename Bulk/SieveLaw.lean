module

public import Bulk.SieveCost
public import Bulk.TurnClaim

/-! # Real weights of the exact flag patterns in one winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve

open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
open scoped ENNReal
open Bulk.Cubic (Vertex)
open Bulk.Turn

variable {N m n : ℕ} [NeZero N] {Z : ℝ≥0∞} {g : Finset (Vertex N) → ℝ≥0∞}

def restrictFlags (b j : ℕ) (A : Finset (Vertex N)) :=
  (region b j).filter fun z => embed N z ∈ A

def Atoms (g : Finset (Vertex N) → ℝ≥0∞) :=
  ∃ w : Finset (Vertex N) → ℝ≥0∞, ∀ V, g V = ∑ A with V ⊆ A, w A

lemma transfer {w : Finset (Vertex N) → ℝ≥0∞} (hw : ∑ A, w A ≠ ∞)
    (hU : U ⊆ region b j) :
    joint (fun A => (w A).toReal) (restrictFlags b j) U =
      (∑ A with U.image (embed N) ⊆ A, w A).toReal := by
  have hi (A) := ENNReal.sum_ne_top.mp hw A (Finset.mem_univ A)
  rw [ENNReal.toReal_sum fun A _ => hi A,Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h : U ⊆ restrictFlags b j A ↔ U.image (embed N) ⊆ A := by
    rw [Finset.image_subset_iff]
    exact ⟨fun h x hx => (Finset.mem_filter.mp (h hx)).2,
      fun h x hx => Finset.mem_filter.mpr ⟨hU hx,h x hx⟩⟩
  by_cases hs : U ⊆ restrictFlags b j A
  · rw [mark_true hs,mul_one,ite_eq_left (h.mp hs)]
  · rw [mark_false hs,mul_zero,ite_eq_right (mt h.mpr hs)]

lemma real_cost (hb : 24 ≤ b) (hp : Fine b p) (hf : b^j ≤ N) (hZ : Z ≠ ∞)
    (hg : Atoms g) (hr : ∀ V, g V ≤ Z * ENNReal.ofReal (p^V.card)) :
    ∑ U ∈ sets b j, price b j p U * (g (U.image (embed N))).toReal ≤
      (g ∅).toReal * (vol b j/2) + Z.toReal := by
  obtain ⟨w,hw⟩ := hg
  have he : g ∅ = ∑ A, w A := by simp [hw]
  have hn (V) := ne_top_of_le_ne_top (ENNReal.mul_ne_top hZ ENNReal.ofReal_ne_top) (hr V)
  have hm : ∑ A, w A ≠ ∞ := he ▸ hn ∅
  have hi (A) := ENNReal.sum_ne_top.mp hm A (Finset.mem_univ A)
  have hu (U) (hU : U ⊆ region b j) :
      joint (fun A => (w A).toReal) (restrictFlags b j) U =
        (g (U.image (embed N))).toReal := by rw [transfer hm hU,hw]
  have bound (U) (hU : U ⊆ region b j) :
      joint (fun A => (w A).toReal) (restrictFlags b j) U ≤ Z.toReal * p^U.card := by
    rw [hu U hU]
    have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top hZ ENNReal.ofReal_ne_top)
      (hr (U.image (embed N)))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hp.1 _),
      Finset.card_image_of_injOn ((embed_inj hf).mono hU)] at hc
  rw [he,ENNReal.toReal_sum fun A _ => hi A]
  refine le_trans (le_of_eq ?_) (cost hb hp ENNReal.toReal_nonneg
    (fun _ => ENNReal.toReal_nonneg) bound)
  exact Finset.sum_congr rfl fun U hU => by rw [hu U (Finset.mem_powerset.mp hU)]

end Bulk.Sieve
