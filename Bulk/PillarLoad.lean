module

public import Bulk.PillarTracks

/-! # Loads and clean lines in a column of tiles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pillars

open Finset Classical Bulk.Block
variable {K R M b j : ℕ} {d : Axis} {t u i : Fin K}
  {I : Set Point} {U : Finset Point} {A : Point → Prop} {f D : Point → ℝ}

def loss (A : Point → Prop) (x : Point) : ℝ := if A x then 0 else 1

def load (R : ℕ) (D : Point → ℝ) (p : Cell K) := ∑ a : Cell R, D (tile p a)

def column (R : ℕ) (D : Point → ℝ) (d : Axis) (t u : Fin K) :=
  ∑ i : Fin K, load R D (atLine d i t u)

def along (D : Point → ℝ) (d : Axis) (t u : Fin K) (w : Lane R) :=
  ∑ l, D (track d t u w l)

def Clean (R : ℕ) (A : Point → Prop) (p : Cell K) := ∀ a : Cell R, A (tile p a)
def Clear (A : Point → Prop) (d : Axis) (t u : Fin K) (w : Lane R) :=
  ∀ l, A (track d t u w l)

lemma loss_nn (A : Point → Prop) (x) : 0 ≤ loss A x := by unfold loss;split <;> simp
lemma load_nn (h : ∀ x, 0 ≤ D x) (R : ℕ) (p : Cell K) : 0 ≤ load R D p :=
  sum_nonneg fun _ _ => h _
lemma along_nn (h : ∀ x, 0 ≤ D x) (d : Axis) (t u : Fin K) (w : Lane R) : 0 ≤ along D d t u w :=
  sum_nonneg fun _ _ => h _

lemma at_most (h : ∀ x, 0 ≤ D x) (p : Cell K) : load R D p ≤ ∑ x ∈ grid K R, D x := by
  rw [sum_tiles]
  exact single_le_sum (f:=load R D) (fun _ _ => load_nn h _ _) (mem_univ p)

lemma column_le (h : ∀ x, 0 ≤ D x) (d : Axis) (t u : Fin K) :
    column R D d t u ≤ ∑ x ∈ grid K R, D x := by
  rw [sum_tiles]
  exact line_le (fun i => load_nn h R i) d t u

lemma along_sum (d : Axis) (t u : Fin K) :
    ∑ w : Lane R, along D d t u w = column R D d t u :=
  track_sum D d t u

lemma along_le (h : ∀ x, 0 ≤ D x) (d : Axis) (t u : Fin K) (w : Lane R) :
    along D d t u w ≤ ∑ x ∈ grid K R, D x := by
  refine le_trans ?_ (column_le h d t u)
  rw [← along_sum]
  exact single_le_sum (fun i _ => along_nn h d t u i) (mem_univ w)

lemma dirty {p : Cell K} (h : ¬ Clean R A p) : 1 ≤ load R (loss A) p := by
  unfold Clean at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  exact le_trans (show 1 ≤ loss A (tile p a) by simp [loss,ha])
    (single_le_sum (f:=fun a => loss A (tile p a)) (fun _ _ => loss_nn _ _) (mem_univ a))

lemma blocked {w : Lane R} (h : ¬Clear A d t u w) : 1 ≤ along (loss A) d t u w := by
  unfold Clear at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  exact le_trans (show 1 ≤ loss A (track d t u w a) by simp [loss,ha])
    (single_le_sum (f:=fun a => loss A (track d t u w a)) (fun _ _ => loss_nn _ _) (mem_univ a))

end Bulk.Pillars
