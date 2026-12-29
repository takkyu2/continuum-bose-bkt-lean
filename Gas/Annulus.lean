-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Adapted from Laws, Winding and Open. Local tests of the flux through an annulus, 2026.
module

public import BoseGas2D.Planar.Winding

/-! # A phase test supported in a square annulus of the actual torus -/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace BoseGas2D.Gas.RingTest

open Planar ScaleState

variable {n : ℕ} [NeZero n] {ν : Edge n → Bool → Measure ℝ} {η : ℝ}

def annulus (l : ℕ) (z : Vertex n) : Finset (Edge n) :=
  univ.filter fun e => 2 * scale l ≤ supDist e.1 z ∧ supDist e.1 z ≤ 8 * scale l

theorem separate {i j : ℕ} (h : i < j) (z : Vertex n) :
    Disjoint (annulus i z) (annulus j z) := by
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  have := (mem_filter.mp he).2.2
  have := (mem_filter.mp hf).2.1
  have := one_le_scale i
  have := scale_lt h
  omega

def inside (l : ℕ) (z x : Vertex n) : ℤ := if supDist x z ≤ 4 * scale l then 1 else 0

def rim (l : ℕ) (z : Vertex n) (e : Edge n) : ℤ :=
  match e.2 with
  | .east => inside l z e.1 - inside l z (e.1.1, e.1.2 - 1)
  | .north => inside l z (e.1.1 - 1, e.1.2) - inside l z e.1

def ramp (l : ℕ) (z x : Vertex n) : ℝ :=
  inside l z x - cutoff (scale l) 4 5 z x

theorem spread (l : ℕ) (z : Vertex n) (e : Edge n) :
    (rim l z e : ℝ) - cocurl (cutoff (scale l) 4 5 z) e = cocurl (ramp l z) e := by
  rcases e with ⟨x,_|_⟩ <;> simp [rim,cocurl,ramp] <;> ring

theorem support {l : ℕ} {z x : Vertex n} (h : ramp l z x ≠ 0) :
    4 * scale l < supDist x z ∧ supDist x z < 5 * scale l := by
  have h1 := one_le_scale l
  constructor
  · by_contra! hh
    exact h (by rw [ramp, cutoff_eq_one h1 (by norm_num) hh]; simp [inside,hh])
  · by_contra! hh
    have he : ¬supDist x z ≤ 4 * scale l := by omega
    exact h (by rw [ramp,cutoff_eq_zero (by norm_num) hh]; simp [inside,he])

theorem near (l : ℕ) {z x y : Vertex n} (h : supDist y x ≤ 1)
    (he : ¬(2 * scale l ≤ supDist x z ∧ supDist x z ≤ 8 * scale l)) :
    inside l z x = inside l z y := by
  have := supDist_triangle y x z
  have := supDist_triangle x y z
  have := supDist_comm x y
  have := one_le_scale l
  unfold inside
  split_ifs <;> first | rfl | omega

theorem rim_support (l : ℕ) (z : Vertex n) {e : Edge n} (he : e ∉ annulus l z) :
    rim l z e = 0 := by
  simp only [annulus,mem_filter,mem_univ,true_and] at he
  rcases e with ⟨x,_|_⟩
  · exact sub_eq_zero.mpr (near l (supDist_south x) he)
  · exact sub_eq_zero.mpr (near l (supDist_west x) he).symm

theorem rim_pair {A : Type} [AddCommGroup A] (l : ℕ) (z : Vertex n) (E : Edge n → A) :
    ∑ e, rim l z e • E e = ∑ x, inside l z x • curl E x := by
  have s₁ : ∑ x : Vertex n, inside l z x • E ((x.1 + 1, x.2), .north) =
      ∑ x : Vertex n, inside l z (x.1 - 1, x.2) • E (x, .north) :=
    Fintype.sum_equiv (Equiv.addRight ((1, 0) : Vertex n)) _ _ fun x => by simp [Prod.add_def]
  have s₂ : ∑ x : Vertex n, inside l z x • E ((x.1, x.2 + 1), .east) =
      ∑ x : Vertex n, inside l z (x.1, x.2 - 1) • E (x, .east) :=
    Fintype.sum_equiv (Equiv.addRight ((0, 1) : Vertex n)) _ _ fun x => by simp [Prod.add_def]
  rw [sum_edge]
  simp only [rim,curl,smul_sub,smul_add,sub_smul,sum_sub_distrib,sum_add_distrib,s₁,s₂]
  abel

def probe (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (l : ℕ) (z : Vertex n) (m : Mask n)
    (Y : Edge n → UnitAddCircle) := phaseTest ν η l (rim l z) (ramp l z) Y m

theorem local_probe (l : ℕ) (z : Vertex n) (m : Mask n) :
    DependsOn (probe ν η l z m) (↑(annulus l z) : Set (Edge n)) := by
  intro Y Y' h
  unfold probe phaseTest
  congr 2
  · refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ annulus l z
    · rw [h e he]
    · rw [rim_support l z he,zero_smul,zero_smul]
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ramp l z x = 0
    · simp [hx]
    have h1 := support hx
    rw [(states ν η l).local_v m m (curl Y) (curl Y') x (fun _ _ => rfl)
      fun y hy => curl_congr fun e he => h e ?_]
    change e ∈ annulus l z
    have := four_le_scale l
    have h2 := supDist_triangle e.1 y x
    have h3 := supDist_triangle e.1 x z
    have h4 := supDist_triangle x e.1 z
    rw [supDist_comm x e.1] at h4
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩

/-- A flux line entering at z and exiting beyond the annulus. -/
def Signal (l : ℕ) (z : Vertex n) (a : ℝ) (Z : Edge n → UnitAddCircle) : Prop :=
  curl Z z = (a : UnitAddCircle) ∧ ∀ x, x ≠ z → supDist x z ≤ 8 * scale l → curl Z x = 0

theorem response {l : ℕ} {z : Vertex n} {a : ℝ} {Z : Edge n → UnitAddCircle}
    (hs : Signal l z a Z) (m : Mask n) (Y : Edge n → UnitAddCircle) :
    probe ν η l z m (Y+Z) = eTurn (a : UnitAddCircle) * probe ν η l z m Y := by
  have hj : ∑ e, rim l z e • Z e = (a : UnitAddCircle) := by
    rw [rim_pair,sum_eq_single z]
    · simp [inside,hs.1]
    · intro x _ hx
      by_cases h : supDist x z ≤ 4 * scale l
      · rw [hs.2 x hx (by omega),smul_zero]
      · simp [inside,h]
    · simp
  have hv : ∑ x, ramp l z x * (states ν η l).v m (curl (Y+Z)) x =
      ∑ x, ramp l z x * (states ν η l).v m (curl Y) x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ramp l z x = 0
    · simp [hx]
    have h1 := support hx
    rw [(states ν η l).local_v m m _ (curl Y) x (fun _ _ => rfl) ?_]
    intro y hy
    have h2 := supDist_triangle y x z
    have h3 := supDist_triangle x y z
    rw [supDist_comm x y] at h3
    have hyz : y ≠ z := by
      intro he
      have : supDist y z = 0 := by simp [he]
      omega
    rw [curl_add,Pi.add_apply,hs.2 _ hyz (by omega),add_zero]
  unfold probe phaseTest
  rw [hv,← eTurn_add]
  congr 1
  simp only [Pi.add_apply,smul_add,sum_add_distrib,hj]
  abel

end BoseGas2D.Gas.RingTest
