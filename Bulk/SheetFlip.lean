module

public import Bulk.SheetPack

/-! # The third coordinate of the projected binomial average is inert -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Finset Classical
open scoped ENNReal
open Planar Phase
open Bulk.RelayShift (Pairs Hits factor flipAvg pool avg)
variable {n b M u : ℕ} [NeZero n] {m : Mask n} {z : Plane}
open Bulk.Roll

lemma fan_two (z : Plane) (u : ℕ) (f : ℝ → ℝ) :
    fan (pad z) u f = (flipAvg (z 1))^[u] ((flipAvg (z 0))^[u] f) := by
  have he : flipAvg ((pad z) 2) = id := by
    funext g x
    change (g x + g (x+0))/2 = g x
    rw [add_zero]
    ring
  rw [fan_prod,he,Function.iterate_id]
  rfl

omit [NeZero n] in
lemma flip_data (a : ℝ) (u : ℕ) (f : ℝ → ℝ) (g : (Vertex n → ℤ) → ℝ) :
    (flipAvg ((a,0) : Data n))^[u] (fun x => f (x.1 - g x.2)) =
      (fun x => (flipAvg a)^[u] f (x.1 - g x.2)) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x
    rw [Function.iterate_succ_apply']
    simp only [flipAvg,Prod.fst_add,Prod.snd_add,add_zero]
    rw [add_sub_right_comm]

omit [NeZero n] in
lemma flip_floor {f : ℝ → ℝ} (hf : Short (pad z) u f) (g : (Vertex n → ℤ) → ℝ) (x : Data n) :
    1 ≤ (flipAvg ((z 1,0) : Data n))^[u]
      ((flipAvg ((z 0,0) : Data n))^[u] (fun x => f (x.1 - g x.2))) x := by
  have h := hf.floor (x.1 - g x.2)
  rw [flip_data,flip_data,← fan_two]
  exact h

end BoseGas2D.Gas.Sheet
