module

public import Bulk.BlockCube
public import Bulk.BlockLine

/-! # A path from an arbitrary retained child to the averaging set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Block



open scoped BigOperators

def Axis.next : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x

variable {b : ℕ} {A : Finset (Cell b)} {f D : Cell b → ℝ}

lemma turn {α : Type*} (d : Axis) (r t u : α) :
    atLine d.next t u r = atLine d r t u := by cases d <;> rfl

lemma turn_two {α : Type*} (d : Axis) (r t u : α) :
    atLine d.next.next u r t = atLine d r t u := by cases d <;> rfl

/-- At least one full transverse line through a retained point misses both holes. -/
lemma Solid.escape (ha : Solid A) {i : Cell b} (hi : i ∈ A) :
    ∃ (d : Axis) (r t u : Fin b), atLine d r t u = i ∧ ∀ s, atLine d s t u ∈ A := by
  obtain ⟨x,y,z⟩ := i
  by_contra! h
  obtain ⟨a,ha'⟩ := h .x x y z rfl
  obtain ⟨c,hc⟩ := h .y y z x rfl
  obtain ⟨e,he⟩ := h .z z x y rfl
  simp only [atLine] at ha' hc he
  have h1 : (a,y,z) ≠ (x,c,z) := by simp; grind
  have h2 : (a,y,z) ≠ (x,y,e) := by simp; grind
  have h3 : (x,c,z) ≠ (x,y,e) := by simp; grind
  have h4 : ({(a,y,z),(x,c,z),(x,y,e)} : Finset (Cell b)) ⊆ Aᶜ := by
    intro i hi'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
    rw [Finset.mem_compl]
    grind
  have h5 := (Finset.card_le_card h4).trans ha
  simp [h1,h2,h3] at h5

lemma Regular.along (h : Regular A f D) (hd : ∀ i, 0 ≤ D i)
    (d : Axis) (r s t u : Fin b) (ha : ∀ i, atLine d i t u ∈ A) :
    (f (atLine d r t u) - f (atLine d s t u))^2 ≤ 2 * b * ∑ i, D (atLine d i t u) :=
  line (fun i => hd (atLine d i t u))
    (fun i j e => h d i j t u e (ha i) (ha j)) s r

def boxMean (f : Cell b → ℝ) (d : Axis) (R T U : Finset (Fin b)) :=
  𝔼 t ∈ T, 𝔼 u ∈ U, 𝔼 r ∈ R, f (atLine d r t u)

lemma box_turn (f : Cell b → ℝ) (d : Axis) (R T U : Finset (Fin b)) :
    boxMean f d.next T U R = boxMean f d R T U := by
  simp only [boxMean,turn]
  symm
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun i _ => Finset.expect_comm _ _ _

lemma box_center (d : Axis) (A : Finset (Cell b)) (f : Cell b → ℝ) :
    boxMean f d (free A) (free A) (free A) = center A f := by
  cases d with
  | z => rfl
  | y => exact (box_turn f .y _ _ _).symm
  | x => exact (box_turn f .x _ _ _).symm.trans (box_turn f .y _ _ _).symm

lemma Regular.close_point (h : Regular A f D) (hd : ∀ i, 0 ≤ D i)
    (ha : Solid A) (hb : 24 ≤ b) {i : Cell b} (hi : i ∈ A) :
    (f i - center A f)^2 ≤ 18 * b * ∑ k, D k := by
  have hg : (free A).Nonempty := Finset.card_pos.mp (by have := ha.free_card; omega)
  obtain ⟨d,r,t,u,rfl,hq⟩ := ha.escape hi
  rw [← box_center d,boxMean,sq_sub_comm]
  refine expect_close hg fun y hy => expect_close hg fun z _ => expect_close hg fun x hx => ?_
  rw [sq_sub_comm]
  have hs (e : Axis) (l k m n : Fin b) (hg : ∀ j, atLine e j m n ∈ A) :
      (f (atLine e l m n) - f (atLine e k m n))^2 ≤ 2 * b * ∑ j, D j :=
    (h.along hd e l k m n hg).trans (mul_le_mul_of_nonneg_left (line_le hd _ _ _) (by positivity))
  have h1 := hs d r x t u hq
  have h2 := hs d.next t y u x (fun _ => free_line _ (Or.inr (Or.inr hx)))
  have h3 := hs d.next.next u z x y (fun _ => free_line _ (Or.inr (Or.inl hx)))
  simp only [turn] at h2 h3
  linarith [three_step (f (atLine d r t u)) (f (atLine d x t u))
    (f (atLine d x y u)) (f (atLine d x y z))]

end Bulk.Block
