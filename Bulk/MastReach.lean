module

public import Bulk.HullBound

/-! # A rare large displacement with an endpoint in a prescribed union of balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Mast
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

def At (L R : ℝ) (O : Fin m → Space) (p : Space) : Prop := ∃ i, Inside L (2*R) (O i) p

def Far (L R s : ℝ) (O : Fin m → Space) (p q : Space) : Prop :=
  (At L R O p ∨ At L R O q) ∧ s ≤ torusNorm L (q-p)

lemma far_meas (L R s : ℝ) (O : Fin m → Space) : Detect (Far L R s O) := by
  have hh {f : Space × Space → Space} (hf : Measurable f) :
      MeasurableSet {z | At L R O (f z)} := by
    rw [show {z | At L R O (f z)} = {z | ∃ i, torusNorm L (f z-O i) < 2*R} by rfl,
      Set.setOf_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_lt
      ((Choice.measurable_torusNorm L).comp (hf.sub measurable_const)) measurable_const
  unfold Detect Far
  rw [Set.setOf_and,Set.setOf_or]
  exact ((hh measurable_fst).union (hh measurable_snd)).inter
    (measurableSet_le measurable_const ((Choice.measurable_torusNorm L).comp
      (measurable_snd.sub measurable_fst)))

lemma swap_far (L R s : ℝ) (O : Fin m → Space) :
    Keel.flip (Keel.test (Far L R s O)) = Keel.test (Far L R s O) := by
  funext p q
  rw [Keel.flip,Keel.test,Keel.test,Far,Far,or_comm,Choice.torusNorm_sub_comm L p q]

lemma root (h : At L R O p) : 1 ≤ roots L R O p := by
  obtain ⟨i,hi⟩ := h
  refine le_trans ?_ (single_le_sum
    (f:=fun j => disk L (2*R) (O j) p) (fun _ _ => zero_le) (mem_univ i))
  rw [disk,ite_eq_left hi]

def penalty (t s : ℝ) := 4 * Real.exp (-(s^2/(8*t)))

lemma penalty_pos (t s : ℝ) : 0 < penalty t s := by unfold penalty;positivity

lemma large (ht : 0 < t) (hs : 0 ≤ s) (he : s ≤ torusNorm L (q-p)) :
    hop L t p q ≤ ENNReal.ofReal (penalty t s) * hop L (2*t) q p := by
  rw [hop,hop,pheat_sub_comm L (2*t),pheat,pheat,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← ENNReal.ofReal_mul (penalty_pos _ _).le]
  exact ENNReal.ofReal_le_ofReal (FreePaths.heat_le_of_far ht hs (he.trans (Choice.torusNorm_le _ _ w)))

end Bulk.Mast
