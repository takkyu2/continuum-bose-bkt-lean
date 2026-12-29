module

public import Bulk.OrderSample

/-! # Mean squared error of every empirical cycle frequency -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Ewens (iid flat flat_unit iid_unit)

variable [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι] [Nonempty ι]
    {o : ι → V} {C : V}

lemma empirical_second (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (o : ι → V) (C : V) :
    avg (iid J (flat ι)) (fun s => (mass (o ∘ s) C)^2) ≤
      mass o C * (mass o C + (Fintype.card J:ℝ)⁻¹) := by
  simp only [sq]
  rw [empirical]
  have hu := flat_unit ι
  have hv := iid_unit J hu
  apply (flat_unit J).bound
  intro a
  refine le_trans (hv.mono (g:=fun s => mass o C * (mass (o ∘ s) C + (Fintype.card J:ℝ)⁻¹))
    fun s => ?_) ?_
  · rw [show mass o C = avg (flat ι) (fun i => mark (o i = C)) from rfl,← avg_right]
    exact hu.mono fun i => mul_le_mul_of_nonneg_left (one_draw o C s a i) (mark_nn _)
  rw [avg_left,avg_add,unbiased,hv.const]

lemma empirical_var (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (o : ι → V) (C : V) :
    avg (iid J (flat ι)) (fun s => (mass o C - mass (o ∘ s) C)^2) ≤
      mass o C * (Fintype.card J:ℝ)⁻¹ := by
  simp only [sub_sq,avg_add,avg_sub,avg_left,(iid_unit J (flat_unit ι)).const,unbiased]
  linarith only [empirical_second J o C]

end Bulk.PD
