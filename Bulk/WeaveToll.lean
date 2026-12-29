module

public import Bulk.WeaveCost

/-! # Cost of the flagged sites inside a single event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sieve.Sharp
open Block Route Wire Classical

variable {b j k : ℕ} {S T U : Finset Point} {p : ℝ}
open scoped ENNReal
open Bulk.Cubic (Vertex)
open Bulk.Turn

variable {N m n : ℕ} [NeZero N] {Z : ℝ≥0∞} {g : Finset (Vertex N) → ℝ≥0∞}

lemma real_cost (hb : 24 ≤ b) (hp : Fine b p) (hp' : 0 < p) (hs : 1 ≤ p*2^j) (hj : j ≠ 0)
    (hf : b^j ≤ N) (hZ : Z ≠ ∞)
    (hg : Atoms g) (hr : ∀ V, g V ≤ Z * ENNReal.ofReal (p^V.card)) :
    ∑ U ∈ sets b j, price b j p U * (g (U.image (embed N))).toReal ≤
      (g ∅).toReal * ((b:ℝ)^6*p*vol b j) + Z.toReal := by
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
  refine le_trans (le_of_eq ?_) (cost hb hp hp' hs hj ENNReal.toReal_nonneg
    (fun _ => ENNReal.toReal_nonneg) bound)
  exact Finset.sum_congr rfl fun U hU => by rw [hu U (Finset.mem_powerset.mp hU)]

lemma pay_toll (hb : 24 ≤ b) (hp : Fine b p) (hp' : 0 < p) (hs : 1 ≤ p*2^j) (hj : j ≠ 0)
    (hf : b^j ≤ N) (hZ : Z ≠ ∞)
    (hg : Atoms g) (hr : ∀ V, g V ≤ Z * ENNReal.ofReal (p^V.card)) (m : ℕ) :
    ∑ U ∈ sets b j, toll b m j p U * g (U.image (embed N)) ≤
      g ∅ * ENNReal.ofReal (4*m*((b:ℝ)^6*p*vol b j)) + Z * ENNReal.ofReal (4*(m:ℝ)) := by
  have h := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (real_cost hb hp hp' hs hj hf hZ hg hr) (by positivity : 0 ≤ 4*(m:ℝ)))
  have hn (V) := ne_top_of_le_ne_top (ENNReal.mul_ne_top hZ ENNReal.ofReal_ne_top) (hr V)
  have hpp := hp.1
  have hv : 0 ≤ vol b j := by unfold vol; positivity
  rw [show 4*(m:ℝ)*((g ∅).toReal*((b:ℝ)^6*p*vol b j)+Z.toReal) =
    (g ∅).toReal*(4*m*((b:ℝ)^6*p*vol b j))+Z.toReal*(4*m) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hn _),
    ENNReal.ofReal_toReal hZ] at h
  refine (le_of_eq ?_).trans h
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun U _ =>
    mul_nonneg (by positivity) (mul_nonneg (price_nn hp.1 _ _ _) ENNReal.toReal_nonneg))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by positivity) (price_nn hp.1 _ _ _)),
    ENNReal.ofReal_toReal (hn _)]
  rfl


theorem absorbed (hb : 24 ≤ b) (hp : Fine b p) (hp' : 0 < p)
    (hs : 1 ≤ p*2^j) (hj : j ≠ 0) (hf : b^j ≤ N) (hZ : Z ≠ ∞)
    (hg : Atoms g) (hr : ∀ V, g V ≤ Z * ENNReal.ofReal (p^V.card))
    (hE : Z ≤ g ∅ * ENNReal.ofReal (p*vol b j)) :
    ∑ U ∈ sets b j, toll b 1 j p U * g (U.image (embed N)) ≤
      g ∅ * ENNReal.ofReal (16 * (b:ℝ)^6 * p * vol b j) := by
  refine (pay_toll hb hp hp' hs hj hf hZ hg hr 1).trans
    ((add_le_add le_rfl (mul_le_mul_left hE _)).trans ?_)
  have hv : 0 ≤ vol b j := by unfold vol; positivity
  rw [mul_assoc (g ∅),← mul_add,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=6) hb') (mul_nonneg hp'.le hv),
    mul_nonneg hp'.le hv]

end Bulk.Sieve.Sharp
