module

public import Bulk.CoveFold
public import Bulk.CoveRate

/-! # Exponential loss for every successive pair of particles on the tagged chain -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

def Loss (v : Space → ℝ≥0∞) (a : ℝ) : Prop :=
  ∀ {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T), T ≤ 1 → ∀ p : Space,
    send hv hL (one_div_pos.mpr hT) p (fun _ => 1) ≤ ENNReal.ofReal (Real.exp (-a * √T))

theorem contraction (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ a : ℝ, 0 < a ∧ Loss v a := by
  obtain ⟨A,hc⟩ := cover hv
  obtain ⟨b,hb,hl⟩ := impact_low hv hi
  have hu := unitCost_pos hc.pos
  refine ⟨unitCost A*b,mul_pos hu hb,?_⟩
  intro L T hv' hL hT hs p
  have ht := one_div_pos.mpr hT
  have hf := plane_loss hv hc hL ht p
  rw [← unfold_pair hv hL ht] at hf
  have hw := add_le_add_right (mul_le_mul_right (hl T hT hs) (ENNReal.ofReal (unitCost A)))
    (∫⁻ y in cell L, ∫⁻ z in cell L, couple hv hL ht p y z)
  have hh := hw.trans hf
  rw [← ENNReal.ofReal_mul hu.le] at hh
  have hm := ENNReal.toReal_mono ENNReal.one_ne_top hh
  have hf' := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_of_nonneg_right (bot_le : (0:ℝ≥0∞) ≤ _)).trans hh)
  rw [ENNReal.toReal_add hf' ENNReal.ofReal_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity)] at hm
  simp only [send,mul_one]
  rw [← ENNReal.ofReal_toReal hf']
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(unitCost A*b) * √T)])

end Bulk.Cove
