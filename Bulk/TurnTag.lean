module

public import Bulk.TurnExtensive
public import Bulk.Cycles

/-! # From a longest cycle to a typical particle -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

open BoseGas2D.Gas (orbit)
variable {n : ℕ} {v : Space → ℝ≥0∞} {L T a c : ℝ}



lemma tag_det (π : Perm (Fin (n+1))) (ha : 0 ≤ a) :
    longest π ≤ a + ∑ i, (if a ≤ ((orbit π i).card:ℝ) then 1 else 0 : ℝ) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1)))
    (fun i => (orbit π i).card) Finset.univ_nonempty
  have h0 : longest π ≤ ((orbit π i).card:ℝ) := Nat.cast_le.mpr (Finset.sup_le hi)
  have hn (j : Fin (n+1)) : 0 ≤ (if a ≤ ((orbit π j).card:ℝ) then 1 else 0 : ℝ) := by
    split <;> simp
  rcases le_total ((orbit π i).card:ℝ) a with h|h
  · exact h0.trans (h.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j)))
  refine h0.trans (le_add_of_nonneg_of_le ha ?_)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (orbit π i))
    fun j _ _ => hn j)
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))
    (fun j hj => by rw [Tag.orbit_eq hj,ite_eq_left h]),Finset.sum_const,nsmul_eq_mul,mul_one]

lemma tag_from_long (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hc : 0 < c)
    (h : 2*c*(n+1) ≤ boseMean v L T (n+1) (fun π _ => longest π)) :
    c ≤ tagMean v L T n (fun k => if c*(n+1) ≤ (k:ℝ) then 1 else 0) := by
  let a := c*(n+1)
  have ht : 0 ≤ a := by unfold a;positivity
  let f (k : ℕ) := (if a ≤ (k:ℝ) then 1 else 0 : ℝ)
  have hf (k : ℕ) : 0 ≤ f k := by unfold f; split <;> simp
  have hh := h.trans (Tag.mono hv hL hT (G := fun π => a + ∑ i, f (orbit π i).card)
    (fun π => tag_det π ht))
  rw [Tag.add v L T (fun _ => a) (fun π => ∑ i, f (orbit π i).card),
    Tag.mean_const hv hL hT,Tag.all_labels hv hL hT hf,Nat.cast_add,Nat.cast_one] at hh
  change c ≤ tagMean v L T n f
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  unfold a at hh
  linarith

end Bulk.Turn
