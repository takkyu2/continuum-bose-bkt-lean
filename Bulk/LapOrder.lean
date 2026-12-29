module

public import Gas.TagSorted
public import Bulk.LapMark

/-! # Sorting the contribution of winding cycles by their actual length -/

@[expose] public section
noncomputable section

open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

namespace Bulk.Lap

open BoseGas2D.Gas BoseGas2D.Gas.LoopChain

variable {S : Type*} [MeasurableSpace S] {W : Type*} [AddCommMonoid W] {ν : Measure S} [SigmaFinite ν]
  {M : W → S → S → ℝ≥0∞} {E : S → S → ℝ} {b : ℕ → W → ℝ≥0∞}

def marked (ν : Measure S) (M : W → S → S → ℝ≥0∞) (b : ℕ → W → ℝ≥0∞) (E : S → S → ℝ)
    (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) (π : Perm ι) :=
    weightedTrace ν M (b (orbit π i).card) E ι i π

lemma marked_map (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (i : ι) (π : Perm ι) :
    marked ν M b E κ (e i) (e.permCongr π) = marked ν M b E ι i π := by
  rw [marked,marked,Tag.relabel,Finset.card_map,weightedTrace_relabel]

theorem sort_marked [Countable W] (hM : ∀ u, Measurable (Function.uncurry (M u)))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ x y, 0 ≤ E x y)
    (n : ℕ) :
    (((n+1)! : ℝ≥0∞)⁻¹ * ∑ π, ∑ i, marked ν M b E (Fin (n+1)) i π) ≤
      ∑ j ∈ Finset.range (n+1), circle ν M (b (j+1)) (j+1) *
        part ν (fun x y => ∑' u, M u x y) E (n-j) := by
  have he (i : Fin (n+1)) :
      ∑ π, marked ν M b E (Fin (n+1)) i π =
      ∑ π, marked ν M b E (Fin (n+1)) 0 π := by
    rw [← (Equiv.swap 0 i).permCongr.sum_comp]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h := marked_map (ν := ν) (M := M) (b := b) (E := E) _ _ (Equiv.swap 0 i) 0 π
    rwa [Equiv.swap_apply_left] at h
  rw [Finset.sum_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_left_comm,Tag.sort (marked ν M b E) marked_map n]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [marked,Tag.card_block]
  have hM' : Measurable (Function.uncurry fun x y => ∑' u, M u x y) := Measurable.tsum hM
  refine (mul_le_mul_right (Finset.sum_le_sum fun σ _ => weightedTrace_le hM hE hE0 j (n-j) σ)
    (((n-j)! : ℝ≥0∞)⁻¹)).trans ?_
  rw [← Finset.mul_sum,sum_lintegral_links hM' hE,mul_left_comm,← mul_assoc
    (((n-j)! : ℝ≥0∞)⁻¹),ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero _)
    (ENNReal.natCast_ne_top _),one_mul]

end Bulk.Lap
