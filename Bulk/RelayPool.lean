module

public import Bulk.RelayAverage

/-! # Selecting a large set of predecessors and averaging collision costs -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset


variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
def loss (P : Prop) := if P then (0:ℝ) else 1

theorem loss_nonneg (P : Prop) : 0 ≤ loss P := by unfold loss; split <;> norm_num
theorem loss_le (P : Prop) : loss P ≤ 1 := by unfold loss; split <;> norm_num

theorem loss_and (P Q : Prop) : loss (P ∧ Q) ≤ loss P + loss Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h,h',loss]

theorem loss_mono {P Q : Prop} (h : P → Q) : loss Q ≤ loss P := by
  by_cases hp : P
  · simp [loss,h hp,hp]
  simpa [loss,hp] using loss_le Q

def Wide (s : Finset X) := 3 * Fintype.card X ≤ 4 * #s
def Many (s : Finset X) := Fintype.card X ≤ 2 * #s

theorem Many.nonempty [Nonempty X] {s : Finset X} (h : Many s) : Nonempty ↥s := by
  have hn : 0 < #s := by have := Fintype.card_pos (α := X); unfold Many at h; omega
  exact Finset.Nonempty.to_subtype (card_pos.mp hn)

theorem loss_prop [Nonempty X] (s : Finset X) :
    av (fun x => loss (x ∈ s)) = 1 - #s / (Fintype.card X : ℝ) := by
  classical
  have hc := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := X))
  have hh : ∑ x, loss (x ∈ s) = (Fintype.card X : ℝ) - #s := by
    have h : ∑ x, (1 - loss (x ∈ s)) = (#s:ℝ) := by
      have h' (x : X) : 1 - loss (x ∈ s) = if x ∈ s then 1 else 0 := by
        by_cases hx : x ∈ s <;> simp [loss,hx]
      simp_rw [h']
      rw [← sum_filter]
      simp
    simp only [sum_sub_distrib,sum_const, card_univ,nsmul_eq_mul,mul_one] at h
    linarith
  rw [av, hh, sub_div,div_self hc.ne']

theorem wide_iff [Nonempty X] {s : Finset X} :
    Wide s ↔ av (fun x => loss (x ∈ s)) ≤ 1/4 := by
  have hc : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [loss_prop]
  unfold Wide
  rw [show 1 - (#s : ℝ) / Fintype.card X ≤ 1/4 ↔
      3 * (Fintype.card X : ℝ) ≤ 4 * #s by field_simp; constructor <;> intro h <;> linarith]
  norm_cast

theorem many_iff [Nonempty X] {s : Finset X} :
    Many s ↔ av (fun x => loss (x ∈ s)) ≤ 1/2 := by
  have hc : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [loss_prop]
  unfold Many
  rw [show 1 - (#s : ℝ) / Fintype.card X ≤ 1/2 ↔
      (Fintype.card X : ℝ) ≤ 2 * #s by field_simp; constructor <;> intro h <;> linarith]
  norm_cast

open Classical in
def pool (s : Finset X) (r : X → Y → Prop) (y : Y) := s.filter fun x => r x y

theorem mem_pool {s : Finset X} {r : X → Y → Prop} {y : Y} {x : X} :
    x ∈ pool s r y ↔ x ∈ s ∧ r x y := by simp [pool]

open Classical in
def live (s : Finset X) (r : X → Y → Prop) := univ.filter fun y => Many (pool s r y)

theorem live_many {s : Finset X} {r : X → Y → Prop} {y : Y} (hy : y ∈ live s r) :
    Many (pool s r y) := by
  classical
  exact (mem_filter.mp hy).2

theorem live_wide [Nonempty X] [Nonempty Y] {s : Finset X} {r : X → Y → Prop} (h : Wide s)
    (hr : av (fun x => av fun y => loss (r x y)) ≤ 1/16) :
    Wide (live s r) := by
  classical
  rw [av_comm] at hr
  have hrow (y : Y) :
      av (fun x => loss (x ∈ pool s r y)) ≤ 1/4 + av (fun x => loss (r x y)) := by
    have h' := av_mono fun x => loss_and (x ∈ s) (r x y)
    simp_rw [← mem_pool] at h'
    rw [av_add] at h'
    exact h'.trans (add_le_add_left (wide_iff.mp h) _)
  have hi (y : Y) : loss (y ∈ live s r) ≤ 4 * av (fun x => loss (r x y)) := by
    by_cases hy : Many (pool s r y)
    · simp only [live,mem_filter,mem_univ,true_and,hy,loss,ite_true]
      exact mul_nonneg (by norm_num) (av_nonneg fun _ => loss_nonneg _)
    · have hn : y ∉ live s r := fun he => hy (live_many he)
      rw [loss,if_neg hn]
      rw [many_iff] at hy
      linarith [hrow y]
  have hl := av_mono hi
  rw [mul_av] at hl
  exact wide_iff.mpr (by linarith)

open Classical in
def bump (K : ℝ) (x y : X) : ℝ := if x = y then K else 1

theorem bump_nonneg {K : ℝ} (hk : 0 ≤ K) (x y : X) : 0 ≤ bump K x y := by
  unfold bump; split <;> first | assumption | exact zero_le_one

theorem bump_mul (A B : ℝ) (x y : X) :
    bump A x y * bump B x y = bump (A*B) x y := by
  unfold bump; split <;> simp

theorem avg_bump [Nonempty X] {K : ℝ} (hk : 0 ≤ K) {s : Finset X} (hs : Many s) (x : X) :
    av (fun y : ↥s => bump K x (y : X)) ≤ 1 + 2 * K / Fintype.card X := by
  classical
  haveI := hs.nonempty
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < (Fintype.card ↥s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (Fintype.card X : ℝ) ≤ 2 * Fintype.card ↥s := by
    rw [Fintype.card_coe]
    exact_mod_cast hs
  by_cases hx : x ∈ s
  · let i : ↥s := ⟨x,hx⟩
    have hi (y : ↥s) : bump K x (y : X) ≤ 1 + if i = y then K else 0 := by
      have hh : i = y ↔ x = (y:X) := Subtype.ext_iff
      by_cases h : x = (y:X) <;> simp [bump,hh,h]
    refine le_trans (av_mono hi) ?_
    rw [av_add,av_const,av,sum_ite_eq,if_pos (mem_univ i)]
    apply add_le_add_right
    rw [div_le_div_iff₀ hc hn]
    nlinarith
  · have hi (y : ↥s) : bump K x (y : X) = 1 := by
      have h : x ≠ (y:X) := fun h => hx (h.symm ▸ y.property)
      simp [bump,h]
    simp_rw [hi]
    rw [av_const]
    exact le_add_of_nonneg_right (by positivity)

end Bulk.Relay
