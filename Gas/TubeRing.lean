module

public import Gas.TubeEndpoint

/-! # Specified winding of an inserted loop, including the translational volume -/

@[expose] public section
noncomputable section
open MeasureTheory Set Equiv
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Disk LoopChain Bath

variable {j k : ℕ} {ρ L h t B : ℝ} {x : Plane} {C X : Fin (k+1) → Plane}

def changes (q : W) (r : Fin (k+1) → W) (i : Fin (k+1)) : W :=
  r (finRotate (k+1) i) - r i + if i = Fin.last k then q else 0

theorem changes_sum (q : W) (r : Fin (k+1) → W) : (∑ i, changes q r i) = q := by
  unfold changes
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp (finRotate (k+1)) r]
  simp

lemma close_terminal (L : ℝ) (q : W) (r : Fin (k+1) → W) (hr : r 0 = 0)
    (hx : X 0 = x) (i : Fin (k+1)) :
    terminal L (x + period L q) X r i =
      X (finRotate (k+1) i) + period L (changes q r i) := by
  unfold terminal changes
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, finRotate_last, hr, hx, if_pos rfl, Unfold.period_add,
      Unfold.period_sub,Unfold.period_zero]
    abel
  | cast i =>
    rw [Fin.snoc_castSucc, finRotate_castSucc, if_neg (Fin.castSucc_ne_last i),
      add_zero,Unfold.period_sub,add_sub_assoc]

lemma links_close (L h : ℝ) (q : W) (r : Fin (k+1) → W) (hr : r 0 = 0) (hx : X 0 = x)
    {H : W → ℝ≥0∞} (hH : H q = 1) (v : Paths j (k+1)) (hv : ∀ i, v i 0 = X i) :
    (∏ i, legKernel (heat h) (v i) (fun _ => terminal L (x + period L q) X r i)) ≤
      flows L h (finRotate (k+1)) H v := by
  unfold flows
  refine le_trans ?_ (ENNReal.le_tsum (changes q r))
  rw [changes_sum,hH,mul_one]
  refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
  rw [close_terminal _ _ _ hr hx, Unfold.liftKernel_eq, hv]

theorem ring_weight (ρ : ℝ) (hL : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (he : ((j:ℝ)+1)*h = t) (q : W) {H : W → ℝ≥0∞} (hH : H q = 1)
    (hp : ∀ x, ∃ C : Fin (k+1) → Plane, Route L t B x (x+period L q) C) :
    ENNReal.ofReal (L^2 * unitMass t B ^ (k+1)) ≤
      old ρ L h 1 j (finRotate (k+1)) H := by
  have hl := one_pos.trans_le hL
  rw [old,close_ring L (weight_meas ρ L h 1 _ _),ENNReal.ofReal_mul (sq_nonneg _),mul_comm,
    ← LoopBounds.volume_cell hl,← setLIntegral_const]
  refine lintegral_mono fun x => ?_
  obtain ⟨C,hp⟩ := hp x
  refine packed_weight ρ hL hh ht he hp.1 hp.2.2.2
    (flows_meas L h (finRotate (k+1)) H) ?_
  intro X hx hf
  obtain ⟨r,h₀,hr⟩ := terminals hl hp hx hf
  exact ⟨_,hr,fun v hv => links_close L h q r h₀ hx hH v hv⟩

end BoseGas2D.Gas.Tube
