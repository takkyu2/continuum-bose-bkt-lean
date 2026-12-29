module

public import Bulk.EmpiricalVector
public import Bulk.FugacityPhysical

/-! # Thermal-scale empirical cycle concentration in arbitrary boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Empirical

open Finset Filter Topology Fugacity Tag
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T V D x y z a b c ε η r s : ℝ} {N n m j k i : ℕ}

open BoseGas2D.Gas (orbit)

lemma scale_dev (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (F : Readout) (ε : ℝ) :
    dev (sample v L T n) F ε =
      boseMean v L T (n+1) (fun π _ => if ε ≤ F n π then 1 else 0) := by
  have hb := Real.sqrt_pos.mpr hT
  have hh := Dilate.average hb hv (Normal.scaled_legal hv hb) (Normal.scaled_law hb v) hL hT
  rw [Real.sq_sqrt hT.le,div_self hT.ne'] at hh
  exact hh _ _

theorem concentration {x : ℝ} (hx : 0 < x) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (z = 1 ↔ critical ≤ x) ∧
    (∑' i : ℕ, vacuum (i+1) * z^(i+1)) = min x critical ∧
    ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ →
      |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ →
      boseMean v L T (n+1) (fun π _ =>
        if ε ≤ ∑ i ∈ Finset.range B, |(∑ a, if (orbit π a).card = i+1 then (1:ℝ) else 0) /
          ((n+1:ℕ):ℝ) - vacuum (i+1) * z^(i+1)/x| then 1 else 0)
        ≤ Real.exp (-c*((n+1:ℕ):ℝ)) := by
  obtain ⟨z,hz,h1,he⟩ := solve hx
  refine ⟨z,hz,h1,saturated hz h1 he,he,fun ε hε B => ?_⟩
  obtain ⟨c,hc,h⟩ := rare hx (vector hx hz h1 he B) hε
  obtain ⟨δ,K,hδ,hK,hu⟩ := physical hx h
  refine ⟨c,hc,δ,K,hδ,hK,fun v L T n hv hT hl hi hd => ?_⟩
  have hL := pos_of_mul_pos_right ((one_pos.trans_le hK).trans_le hl) (Real.sqrt_nonneg _)
  have ht := hu v L T n hv hT hl hi hd
  rw [scale_dev hv hL hT] at ht
  exact ht

end Bulk.Empirical
