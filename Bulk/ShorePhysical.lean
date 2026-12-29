module

public import Bulk.ShoreThermal

/-! # Short-cycle mass in a general region and in the whole gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

open BoseGas2D.Gas (orbit)

theorem local_bound {ε C r : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Space → ℝ≥0∞) (d T : ℝ) (B : ℕ),
      IsRepulsive v → 0 < strength v → 0 < d → 0 < T → critical * (Real.sqrt T)^3 ≤ d →
      d * strength v ^3 ≤ δ → 4*(3+r)*(d*strength v/T)*B ≤ C + Real.log B →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (N : ℕ), L₀ ≤ L → (N:ℝ) ≤ d*L^3 →
      ∀ f : Space → ℝ, Measurable f → (∀ x u, f (x+period L u) = f x) → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∀ a : ℝ, num v L T B f N a / den v L T N ≤
        Real.exp (r*(d*strength v/T)*(vol L f*(critical * (Real.sqrt T)^3 + ε*d)-a)) := by
  obtain ⟨δ,hδ,h⟩ := admissible he hC hr
  refine ⟨δ,hδ,fun v d T B hv hi hd hT hc hδ' hB => ?_⟩
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp
    ((h v d T B hd hT hc hδ' hB).and (activity hv hi hd hT))
  refine ⟨max 1 L₀, le_max_left _ _,fun L N hL hN f hf hp h₀' h₁ a => ?_⟩
  have hu := (le_max_right _ _).trans hL
  have hl := one_pos.trans_le ((le_max_left _ _).trans hL)
  have hx := vol_nn L f
  have ht := critical_pos
  exact bound hv hl hT hf hp h₀' h₁ (by positivity) (by positivity) ((h₀ L hu).1 f)
    (fun j hj => (h₀ L hu).2 j ((Nat.cast_le.mpr hj).trans hN)) a

lemma whole (v : Space → ℝ≥0∞) (L T : ℝ) (B n : ℕ) (a : ℝ) :
    num v L T B (fun _ => 1) n a / den v L T n =
      boseMean v L T n (fun π _ => if a ≤ ∑ i, (if (orbit π i).card ≤ B then (1:ℝ) else 0)
        then 1 else 0) := by
  rw [Tag.mean_eq]
  unfold num den event Tag.mass
  congr 2
  refine sum_congr rfl (fun π _ => ?_)
  by_cases h : a ≤ ∑ i, (if (orbit π i).card ≤ B then (1:ℝ) else 0)
  · simp only [h,Tag.weight,shiftTrace,mask,total,score,↓reduceIte,one_mul] <;> simp
  · simp only [h,Tag.weight,shiftTrace,mask,total,score,↓reduceIte,one_mul] <;> simp

theorem global_bound {ε C r : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Space → ℝ≥0∞) (d T : ℝ) (B : ℕ),
      IsRepulsive v → 0 < strength v → 0 < d → 0 < T → critical * (Real.sqrt T)^3 ≤ d →
      d * strength v ^3 ≤ δ → 4*(3+r)*(d*strength v/T)*B ≤ C + Real.log B →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L : ℝ) (N : ℕ), L₀ ≤ L → (N:ℝ) ≤ d*L^3 →
      boseMean v L T N (fun π _ =>
        if (critical*(Real.sqrt T)^3 + ε*d)*L^3 ≤ ∑ i, (if (orbit π i).card ≤ B then (1:ℝ) else 0)
        then 1 else 0) ≤ Real.exp (-(r*ε/2)*(d*strength v/T)*(d*L^3)) := by
  obtain ⟨δ,hδ,h⟩ := local_bound (half_pos he) hC hr
  refine ⟨δ,hδ,fun v d T B hv hi hd hT hc hδ' hB => ?_⟩
  obtain ⟨L₀,hL₀,hu⟩ := h v d T B hv hi hd hT hc hδ' hB
  refine ⟨L₀,hL₀,fun L N hL hN => ?_⟩
  have hl := one_pos.trans_le (hL₀.trans hL)
  have hs : vol L (fun _ => 1) = L^3 := by
    simp [vol,setLIntegral_const,Unfold.volume_cell hl,ENNReal.toReal_ofReal (by positivity : 0 ≤ L^3)]
  rw [← whole]
  refine (hu L N hL hN (fun _ => 1) measurable_const (by intros;rfl)
    (fun _ => zero_le_one) (fun _ => le_rfl) _).trans_eq ?_
  rw [hs]
  congr 1
  ring

end Bulk.Shore
