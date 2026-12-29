module

public import Bulk.TwistAxis

/-! # Exponent proportional to the length of the box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic Layers BoseGas2D.Gas.Phase

def good (M : ℕ) (z : Space) (a : Fin 3) (m : Mask n) :=
  supported (view a) {m | ¬damp M (pole z a) m (rate (pole z a))} m

theorem stack_damp (m : Mask n) (z : Space) (a : Fin 3) (hz : |z a| ≤ 1/2)
    (h : good M z a m) (b : ℕ) :
    cubicDamp (M*b) z m (rate (pole z a) ^ (b*(n/2))) := by
  unfold good supported at h
  obtain ⟨I,hI,hi⟩ := exists_subset_card_eq h
  let S := I.image (layer a)
  have hc : S.card = n/2 := by
    unfold S
    rw [card_image_of_injective _ (show Function.Injective (layer (n:=n) a)
        from fun _ _ he => congrArg Prod.snd he),hi]
  let v (l : Layer n) := if l ∈ S then rate (pole z a)^b else 1
  have hp : |pole z a 0| ≤ 1/2 := by simpa using hz
  have h₀ := (rate_bounds hp).1
  have hv : ∏ l, v l = rate (pole z a) ^ (b*(n/2)) := by
    calc ∏ l, v l = ∏ l ∈ S, v l :=
          (prod_subset (subset_univ S) (fun l _ h => ite_eq_right h)).symm
      _ = ∏ _l ∈ S, rate (pole z a) ^ b := prod_congr rfl (fun l hl => ite_eq_left hl)
      _ = _ := by rw [prod_const,hc,pow_mul]
  rw [← hv]
  refine on_planes m z v (fun l => by unfold v; split <;> positivity) ?_
  intro l
  unfold v
  split_ifs with hl
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    have he := hI hi
    simp only [mem_filter,Set.mem_ofPred_eq,not_not] at he
    exact to_layer i m (damp_many hp he.2 b)
  · exact damp_one _ _ _

end Bulk.Vector
