module

public import Bulk.InletTime

/-! # Choosing a common even mesh for both cycle lengths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Rivulet
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {o x y z : Space} {L T s t h a b c d ε R : ℝ}
    {n j k m i p r : ℕ} {U V K : ℝ≥0∞}

structure Shape (v : Space → ℝ≥0∞) (L T s ε : ℝ) (o : Space) (q i : ℕ) : Prop where
  valid : IsRepulsive v
  period : 0 < L
  temperature : 0 < T
  span : 0 < q
  long : 4 ≤ i
  time : s = q * (1/T)
  cell : ball o (Brook.radius s) ⊆ Bulk.cell L
  range : ∀ z, Brook.radius s < ‖z‖ → v z = 0
  small : 0 < ε
  roomy : Wide (Brook.radius s) (1/T) ε

variable {q : ℕ}

lemma Shape.pos (w : Shape v L T s ε o q i) : 0 < s := by
  have := w.span;have := w.temperature
  rw [w.time];positivity

def fine (m : ℕ) := 2*m+1

lemma refining : Tendsto fine atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun m => by unfold fine;change m ≤ _;omega) tendsto_id

lemma timing (t : ℝ) (j : ℕ) : duration (t/(j+1)) j = t := by
  rw [duration,mul_div_cancel₀ _ (by positivity)]

lemma Shape.setup (w : Shape v L T s ε o q i) (m : ℕ) :
    Brook.Setup v L T s (1/T/(fine m + 1)) o (q*(m+1)) (m+1) (fine m) (i*q) := by
  have hq := w.span
  have hi := w.long
  have ht := w.temperature
  have he : fine m+1 = 2*(m+1) := by unfold fine;omega
  have hh : 2*((m+1:ℕ):ℝ)*(1/T/(fine m+1)) = 1/T := by
    have ha := timing (1/T) (fine m)
    have he' : ((fine m):ℝ)+1 = 2*((m+1:ℕ):ℝ) := by exact_mod_cast he
    rw [← he']
    exact ha
  refine ⟨w.valid,w.period,ht,⟨by positivity,by positivity,?_⟩,w.cell,w.range,he,hh,
    by positivity,?_⟩
  · rw [Nat.cast_mul,w.time]
    conv_rhs => rw [← hh]
    ring
  · rw [Nat.mul_assoc i]
    exact Nat.mul_le_mul_right _ hi

end Bulk.Rivulet
