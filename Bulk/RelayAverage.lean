module

public import Mathlib

/-! # Uniform averages and independent blocks of coordinates -/

@[expose] public section
noncomputable section

namespace Bulk.Relay
open Finset

section Average
variable {X Y : Type*} [Fintype X] [Fintype Y]

def av (f : X → ℝ) := (∑ x, f x) / Fintype.card X

theorem av_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

theorem av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem av_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

@[simp] theorem av_const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  have h : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem av_mul (f : X → ℝ) (c : ℝ) : av (fun x => f x * c) = av f * c := by
  rw [av, av, ← sum_mul]
  ring

theorem mul_av (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f := by
  rw [av, av, ← mul_sum]
  ring

theorem av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  rw [av, av, av, sum_add_distrib, add_div]

theorem av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  rw [av, av, av, sum_sub_distrib, sub_div]

theorem av_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

theorem av_comm (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av fun x => f x y) := by
  simp only [av, ← sum_div]
  rw [sum_comm]
  ring

theorem av_prod (f : X × Y → ℝ) : av f = av (fun x => av fun y => f (x,y)) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  ring

theorem av_equiv (e : X ≃ Y) (f : Y → ℝ) : av (fun x => f (e x)) = av f := by
  rw [av, av, Equiv.sum_comp e, Fintype.card_congr e]

theorem av_le [Nonempty X] {c : ℝ} {f : X → ℝ} (h : ∀ x, f x ≤ c) : av f ≤ c :=
  (av_mono h).trans_eq (av_const _)

theorem av_prod_le {f g : X → ℝ} {C : ℝ}
    (hf : av (fun x => f x * f x) ≤ C) (hg : av (fun x => g x * g x) ≤ C) :
    av (fun x => f x * g x) ≤ C := by
  have h := av_mono fun x => show 2 * (f x * g x) ≤ f x * f x + g x * g x by
    nlinarith [sq_nonneg (f x - g x)]
  rw [mul_av, av_add] at h
  linarith

end Average

variable {I A : Type*}

def Uses (s : Set I) (f : (I → A) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

variable {s t : Set I} {f g : (I → A) → ℝ}

theorem Uses.mono (h : Uses s f) (hst : s ⊆ t) : Uses t f :=
  fun x y e => h x y fun i hi => e i (hst hi)

theorem Uses.mul (hf : Uses s f) (hg : Uses s g) : Uses s fun x => f x * g x :=
  fun x y h => congrArg₂ (· * ·) (hf x y h) (hg x y h)

theorem Uses.union (hf : Uses s f) (hg : Uses t g) :
    Uses (s ∪ t) fun x => f x * g x :=
  (hf.mono Set.subset_union_left).mul (hg.mono Set.subset_union_right)

variable [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

theorem Uses.indep (hf : Uses s f) (hg : Uses t g) (hst : Disjoint s t) :
    av (fun x => f x * g x) = av f * av g := by
  classical
  let X := I → A
  let swap : X × X → X × X := fun p =>
    (fun i => if i ∈ s then p.2 i else p.1 i,fun i => if i ∈ s then p.1 i else p.2 i)
  have he : Function.Involutive swap := by
    rintro ⟨x,y⟩
    ext i <;> by_cases h : i ∈ s <;> simp [swap,h]
  have h := av_equiv (Function.Involutive.toPerm swap he)
    (fun p : X × X => f p.1 * g p.1)
  have hh (p : X × X) : f (swap p).1 * g (swap p).1 = f p.2 * g p.1 := by
    rw [hf (swap p).1 p.2 (fun i hi => by simp [swap,hi]),
        hg (swap p).1 p.1 (fun i hi => by
          have hn : i ∉ s := fun h' => Set.disjoint_left.mp hst h' hi
          simp [swap,hn])]
  change av (fun p : X × X => f (swap p).1 * g (swap p).1) = _ at h
  simp_rw [hh] at h
  rw [av_prod, av_prod] at h
  simp only [av_const,av_mul,mul_av] at h
  exact h.symm

end Bulk.Relay
