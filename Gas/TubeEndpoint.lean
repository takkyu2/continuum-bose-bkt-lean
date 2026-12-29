module

public import Gas.TubeWeight
public import Gas.OpenPass
import BoseGas2D.Gas.ChoiceTorus

/-! # Consistent endpoint lifts for both open chains and loops of prescribed winding -/

@[expose] public section
noncomputable section
open MeasureTheory Set Equiv
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Disk LoopChain Bath

variable {j k : ℕ} {ρ L h t B : ℝ} {x y : Plane} {C X : Fin (k+1) → Plane}

def terminal (L : ℝ) (y : Plane) (X : Fin (k+1) → Plane) (r : Fin (k+1) → W)
    (i : Fin (k+1)) : Plane :=
  (Fin.snoc (fun a : Fin k => X a.succ + period L (r a.succ)) y : Fin (k+1) → Plane) i -
    period L (r i)

lemma triangle (a b c : Plane) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)

lemma terminals (hL : 0 < L) (hp : Route L t B x y C) (hx : X 0 = x)
    (hf : Fits L C X) :
    ∃ r : Fin (k+1) → W, r 0 = 0 ∧ ∀ i, ‖terminal L y X r i - X i‖ ≤ 3 := by
  have hr (i : Fin (k+1)) : ∃ a : W, (i = 0 → a = 0) ∧ ‖X i + period L a - C i‖ ≤ 1 := by
    by_cases hi : i = 0
    · exact ⟨0,fun _ => rfl,by simp [hi,hx,hp.1,Unfold.period_zero]⟩
    obtain ⟨u,hu⟩ := Disk.exists_torusNorm_eq hL (X i - C i)
    refine ⟨u,fun h => (hi h).elim,?_⟩
    rw [add_sub_right_comm, ← hu]
    exact hf i
  choose r h₀ ha using hr
  refine ⟨r, h₀ 0 rfl,fun i => ?_⟩
  rw [terminal,← sub_add_eq_sub_sub]
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, add_comm (period L _)]
    have he := triangle y (C (Fin.last k)) (X (Fin.last k) + period L (r (Fin.last k)))
    rw [norm_sub_rev (C _) (X _ + _)] at he
    linarith [hp.2.2.1,ha (Fin.last k)]
  | cast i =>
    rw [Fin.snoc_castSucc, add_comm (period L _)]
    have he := triangle (X i.succ + period L (r i.succ)) (C i.succ)
      (X i.castSucc + period L (r i.castSucc))
    have hg := triangle (C i.succ) (C i.castSucc) (X i.castSucc + period L (r i.castSucc))
    rw [norm_sub_rev (C i.castSucc) _] at hg
    linarith [hp.2.1 i,ha i.succ,ha i.castSucc]

lemma links_open (L h : ℝ) (y : Plane) (r : Fin (k+1) → W)
    (v : Paths j (k+1)) (hv : ∀ i, v i 0 = X i) :
    (∏ i, legKernel (heat h) (v i) (fun _ => terminal L y X r i)) ≤
      chainLinks (jump L h) (endWeight L h y) k v := by
  rw [Fin.prod_univ_castSucc, chainLinks]
  refine mul_le_mul' (Finset.prod_le_prod' fun i _ => ?_) ?_
  · refine le_trans ?_ (ENNReal.le_tsum
      (f := fun u => liftKernel L h u (v i.castSucc) (v i.succ)) (r i.succ - r i.castSucc))
    rw [Unfold.liftKernel_eq,hv,terminal,Fin.snoc_castSucc,Unfold.period_sub,add_sub_assoc]
  · refine le_trans ?_ (ENNReal.le_tsum
      (f := fun u => liftKernel L h u (v (Fin.last k)) (fun _ => y)) (-r (Fin.last k)))
    rw [Unfold.liftKernel_eq,terminal,Fin.snoc_last,Unfold.period_neg,sub_eq_add_neg]

theorem route_open (ρ : ℝ) (hL : 1 ≤ L) (hh : 0 < h) (ht : 0 < t) (he : ((j:ℝ)+1)*h = t)
    (hp : Route L t B x y C) :
    ENNReal.ofReal (unitMass t B ^ (k+1)) ≤ openMass ρ L h 1 j k x y := by
  refine packed_weight ρ hL hh ht he hp.1 hp.2.2.2
    (measurable_chainLinks (measurable_jump L h j) (measurable_endWeight L h y j) k) ?_
  intro X hx hf
  obtain ⟨r,_,hr⟩ := terminals (one_pos.trans_le hL) hp hx hf
  exact ⟨_,hr,fun v hv => links_open L h y r v hv⟩

end BoseGas2D.Gas.Tube
