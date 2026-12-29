module

public import Bulk.ShiftSelect

/-! # A uniform lower bound for payoffs on full cubic winding data -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.RelayShift

open MeasureTheory Finset Classical BoseGas2D
open scoped ComplexConjugate
open BoseGas2D.Gas.Phase

open Bulk.Vector Bulk.Cubic Bulk.Layers
variable {n M : ℕ} [NeZero n] {z : Space} {m : Mask n}

def roll3 (z : Fin 3 → Data n) (u : ℕ) (f : Data n → ℝ) :=
  (flipAvg (z 2))^[u] ((flipAvg (z 1))^[u] ((flipAvg (z 0))^[u] f))

lemma multi {u : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ready M z m)
    (hu : 1/2 ≤ factor (n/6) u)
    {f : Data n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, c ≤ roll3 (stepAt n z) u f x) :
    (Fintype.card (Coins n M):ℝ)*(c/8) ≤
      ∑ x : Coins n M, f (Bulk.Phase.flux z (current m x),divergence (current m x)) := by
  obtain ⟨S,hs,he⟩ := find_stacks h
  obtain ⟨T,d,t,hT⟩ := triple (k:=n/6) S (fun i => by rw [hs];omega)
  have hh := three d (z:=stepAt n z) (fun j i hi => he j i (t j hi))
    (u:=u) (fun j => by rw [hT];exact hu) hf hc hb 0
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
  rwa [show c/8=c/2/2/2 by ring]

end Bulk.RelayShift
