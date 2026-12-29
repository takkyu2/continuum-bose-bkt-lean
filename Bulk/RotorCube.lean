module

public import Bulk.RotorRate
public import Bulk.ShiftBudget
public import Bulk.RotorCost

/-! # A cubic test for any cost with large binomial averages -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open RelayShift MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Bulk.Vector Bulk.Cubic Bulk.Layers
variable {n M : ℕ} [NeZero n] {z : Space} {m : Mask n}

lemma extract_cube {u : ℕ} {b : ℝ} (hc : 0 ≤ b) (h : ready M z m)
    (hu : b ≤ factor (n/6) u)
    {f : Data n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, 1 ≤ roll3 (stepAt n z) u f x) :
    (Fintype.card (Coins n M):ℝ)*(b^3) ≤
      ∑ x : Coins n M, f (Bulk.Phase.flux z (current m x),divergence (current m x)) := by
  obtain ⟨S,hs,he⟩ := find_stacks h
  obtain ⟨T,d,t,hT⟩ := triple (k:=n/6) S (fun i => by rw [hs];omega)
  have hh := extract_three hc d (z:=stepAt n z) (fun j i hi => he j i (t j hi))
    (u:=u) (fun j => by rw [hT];exact hu) hf zero_le_one hb 0
  have ht (x : Layer n → Planar.Coins n M) :
      ∑ i, entry z m i (x i) =
      (Bulk.Phase.flux z (current m (pack n M x)),divergence (current m (pack n M x))) := by
    apply Prod.ext
    · rw [Prod.fst_sum,flux_pack]
      rfl
    · rw [Prod.snd_sum,divergence_pack]
      rfl
  unfold pool avg at hh
  simp_rw [zero_add,ht] at hh
  rw [← Equiv.sum_comp (pack n M),← Fintype.card_congr (pack n M),mul_comm]
  have hp : 0 < (Fintype.card (Layer n → Planar.Coins n M):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← le_div_iff₀ hp]
  rwa [show b^3=b*(b*(b*1)) by ring]

def fee (M u : ℕ) (b : ℝ) (z : Space) (A : Mask n) :=
  if ready M z A ∧ b ≤ factor (n/6) u then b^3 else 0

lemma fee_pos {b : ℝ} (hb : 0 ≤ b) (M u : ℕ) (z : Space) (A : Mask n) :
    0 ≤ fee M u b z A := by unfold fee;split <;> positivity

def probe (M : ℕ) {b : ℝ} (hb : 0 ≤ b) {u : ℕ} {f : ℝ → ℝ} (hf : Short z u f) : Test M where
  z := z
  jump _ _ := 0
  still _ := rfl
  pay := f
  meas := hf.meas
  nonneg := hf.nn
  zero := hf.zero
  minimum := by
    intro X S H
    have h := finite_values S H hf.fin
    have hn : h.toFinset.Nonempty := ⟨_,h.mem_toFinset.mpr ⟨0,rfl⟩⟩
    obtain ⟨v,hv,hb⟩ := exists_min_image h.toFinset id hn
    obtain ⟨a,rfl⟩ := h.mem_toFinset.mp hv
    exact ⟨a,fun b => hb _ (h.mem_toFinset.mpr ⟨b,rfl⟩)⟩
  budget := fee M u b z
  pos := fee_pos hb M u z
  valid := by
    intro n _ A g
    simp only [Bulk.Phase.lineSum,zero_mul,sum_const_zero,add_zero]
    unfold fee
    split
    · rename_i hv
      refine extract_cube hb hv.1 hv.2 (f:=fun y => f (y.1 - g y.2)) (fun _ => hf.nn _) ?_
      intro x
      rw [roll_box,← fan_box]
      exact hf.floor _
    rw [mul_zero]
    exact sum_nonneg fun _ _ => hf.nn _

end Bulk.Roll
