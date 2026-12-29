module

public import Bulk.SheetFlip
public import Bulk.ShiftTarget

/-! # The two independent binomial averages -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open Finset Classical Phase
open Bulk.RelayShift (coin price price_nn price_le price_meas hit_one flip_expansion
  near inside alpha alpha_pos localMass coin_nn coin_target window window_mass window_sub subset_floor)
open Bulk.Roll (Cost fan)
variable {m n : ℕ} {z : Plane} {w : Fin 2 → ℤ} {a G L D J H U r t : ℝ}

def rect (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range (n+1), coin n j * ∑ i ∈ range (n+1), coin n i * f i j

lemma rect_floor {I J : Finset ℕ} {c b : ℝ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ i j, 0 ≤ f i j)
    (hI : I ⊆ range (n+1)) (hJ : J ⊆ range (n+1))
    (hc : 0 ≤ c) (hi : c ≤ ∑ i ∈ I, coin n i) (hj : c ≤ ∑ j ∈ J, coin n j)
    (hb : 0 ≤ b)
    (h : ∀ i ∈ I, ∀ j ∈ J, b ≤ f i j) : c^2*b ≤ rect n f := by
  rw [show c^2*b = c*(c*b) by ring]
  refine subset_floor (fun j => sum_nonneg fun i _ => mul_nonneg (coin_nn _ _) (hf _ _))
    hJ hj (by positivity) ?_
  intro j hj'
  exact subset_floor (fun i => hf i j) hI hi hb (fun i hi' => h i hi' j hj')

lemma window_floor (hm : 4 ≤ m) {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (h : ∀ i ∈ window m, ∀ j ∈ window m, 1 ≤ f i j) :
    alpha^2 ≤ rect (2*m) f := by
  simpa using rect_floor hf (window_sub hm) (window_sub hm)
    alpha_pos.le (window_mass hm) (window_mass hm) zero_le_one h

lemma target_floor {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    {i j : ℕ} {U b : ℝ} (hm : 1 ≤ m) (hU : 2*U ≤ m)
    (hi : |(i:ℝ)-m| ≤ U) (hj : |(j:ℝ)-m| ≤ U)
    (hb : 0 ≤ b) (h : b ≤ f i j) : localMass m U ^ 2 * b ≤ rect (2*m) f := by
  have hs (a : ℕ) (ha : |(a:ℝ)-m| ≤ U) : ({a} : Finset ℕ) ⊆ range (2*m+1) := by
    have e : (a:ℝ) ≤ 2*m := by linarith [le_abs_self ((a:ℝ)-m)]
    exact singleton_subset_iff.mpr (mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast e)))
  have hp (a : ℕ) (ha : |(a:ℝ)-m| ≤ U) : localMass m U ≤ ∑ x ∈ ({a}:Finset ℕ), coin (2*m) x :=
    by simpa using coin_target hm hU ha
  exact rect_floor hf (hs _ hi) (hs _ hj) (by unfold localMass;positivity)
    (hp _ hi) (hp _ hj) hb (by simpa using h)

end BoseGas2D.Gas.Sheet
