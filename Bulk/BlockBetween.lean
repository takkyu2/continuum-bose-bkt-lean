module

public import Bulk.BlockFace

/-! # A factor 240/b across adjacent boxes with up to two holes each -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open scoped BigOperators

variable {b : ℕ} {A C : Finset (Cell b)} {f g D E : Cell b → ℝ}

def Join (A C : Finset (Cell b)) (f g D E : Cell b → ℝ) (d : Axis) (r s : Fin b) : Prop :=
  ∀ t u, atLine d r t u ∈ A → atLine d s t u ∈ C →
    (f (atLine d r t u) - g (atLine d s t u))^2 ≤ D (atLine d r t u) + E (atLine d s t u)

theorem between (ha : Solid A) (hc : Solid C) (hb : 24 ≤ b)
    (hd : ∀ i, 0 ≤ D i) (he : ∀ i, 0 ≤ E i)
    (hf : Regular A f D) (hg : Regular C g E) {d : Axis} {r s : Fin b}
    (hj : Join A C f g D E d r s) :
    b * (center A f - center C g)^2 ≤ 240 * ((∑ i, D i) + ∑ i, E i) := by
  let S := free A ∩ free C
  have hs : Big S := ha.shared hc hb
  have h1 := hf.face hd ha hb d r hs Finset.inter_subset_left
  have h3 := hg.face he hc hb d s hs Finset.inter_subset_right
  have h2 : b * (faceMean f d r S - faceMean g d s S)^2 ≤ 8 * ∑ i, (D i + E i) := by
    refine column_bound d hs hs (fun i => add_nonneg (hd i) (he i)) ?_
    intro t ht u _
    have ht' := Finset.mem_inter.mp ht
    refine (hj t u (free_line _ (.inr (.inl ht'.1)))
      (free_line _ (.inr (.inl ht'.2)))).trans ?_
    rw [Finset.sum_add_distrib]
    refine le_trans (add_le_add (Finset.single_le_sum (f := fun k => D (atLine d k t u))
        (fun k _ => hd _) (Finset.mem_univ r)) (Finset.single_le_sum (f := fun k => E (atLine d k t u))
        (fun k _ => he _) (Finset.mem_univ s))) ?_
    have h0 : (1:ℝ) ≤ 2 * b := by
      have h' : (24:ℝ) ≤ b := by exact_mod_cast hb
      linarith
    exact le_mul_of_one_le_left (add_nonneg (Finset.sum_nonneg fun _ _ => hd _)
      (Finset.sum_nonneg fun _ _ => he _)) h0
  rw [Finset.sum_add_distrib] at h2
  rw [sq_sub_comm] at h3
  linarith [mul_le_mul_of_nonneg_left
    (three_step (center A f) (faceMean f d r S) (faceMean g d s S) (center C g))
    (Nat.cast_nonneg b : (0:ℝ) ≤ _)]

end Bulk.Block
