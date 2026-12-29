module

public import Bulk.RotorLinear
public import Bulk.RotorTags

/-! # Monotonicity on an individual coset of the winding group -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Finset Classical RelayShift

variable {z : Space} {a c : ℝ} {m n : ℕ} {f g : ℝ → ℝ}
variable {x y : ℝ} {J : Type} {T : Tags z J}

lemma flip_shift (h : ∀ w : Wind, f (x+code z w) ≤ g (y+code z w)) (i : Fin 3) (w : Wind) :
    flipAvg (z i) f (x+code z w) ≤ flipAvg (z i) g (y+code z w) := by
  have hi := h (w + Pi.single i 1)
  rw [code_add,code_axis,← add_assoc,← add_assoc] at hi
  exact div_le_div_of_nonneg_right (add_le_add (h w) hi) (by norm_num)

lemma fan_shift (h : ∀ w : Wind, f (x+code z w) ≤ g (y+code z w)) (n : ℕ) (w : Wind) :
    fan z n f (x+code z w) ≤ fan z n g (y+code z w) := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    rw [add_comm n 1,fan_add,fan_add]
    exact flip_shift (flip_shift (flip_shift ih 0) 1) 2 w

lemma fan_at (h : ∀ w : Wind, f (x+code z w) ≤ g (y+code z w)) (n : ℕ) :
    fan z n f x ≤ fan z n g y := by
  simpa only [code_zero,add_zero] using fan_shift h n 0

def blank (x : ℝ) := if x = 0 then (0:ℝ) else 2

lemma blank_fan (hz : Function.Injective (code z)) (hn : 1 ≤ n) (x : ℝ) :
    1 ≤ fan z n blank x := by
  have h (t : ℝ) : 1 ≤ flipAvg (z 0) blank t := by
    simp only [flipAvg,blank]
    by_cases ht : t = 0
    · simp [ht,nonzero_axis hz 0]
    rw [ite_eq_right ht]
    split <;> norm_num
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,fan_add]
  exact fan_floor (flip_floor (flip_floor h (z 1)) (z 2)) z k x

lemma Tags.inj (T : Tags z J) (hz : Function.Injective (code z))
    {i j : J} {u v : Wind} (he : T.val i + code z u = T.val j + code z v) :
    i = j ∧ u = v := by
  have h' := T.apart i j (v-u) (by rw [code_sub];linarith only [he])
  rw [h'] at he
  exact ⟨h',hz (add_left_cancel he)⟩

end Bulk.Roll
