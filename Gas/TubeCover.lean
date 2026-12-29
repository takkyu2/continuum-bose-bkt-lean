module

public import Gas.TubeSorted

/-! # Two winding choices cover all complementary winding sectors -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tube
open Disk LoopChain Bath

variable {j k n : ℕ} {ρ L h t B : ℝ} {p q : W} {H : W → ℝ≥0∞}

def Arrives (L t B : ℝ) (k : ℕ) (q : W) := ∀ x, ∃ C : Fin (k+1) → Plane,
  Route L t B x (x+period L q) C

lemma cover_old (ρ L h : ℝ) (j : ℕ) (σ : Perm (Fin n)) (hc : ∀ v, 1 ≤ H (p+v) + H (q+v)) :
    old ρ L h 1 j σ (fun _ => 1) ≤
      old ρ L h 1 j σ (fun v => H (p+v)) + old ρ L h 1 j σ (fun v => H (q+v)) := by
  unfold old
  rw [← lintegral_add_left (weight_meas ρ L h 1 σ (fun v => H (p+v)))]
  refine lintegral_mono fun v => ?_
  simp only [weight, ← add_mul]
  refine mul_le_mul_left ?_ _
  unfold flows
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  exact mul_le_mul_right (hc _) _

theorem cover_sector (hρ : 0 < ρ) (hL : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (he : ((j:ℝ)+1)*h = t) (hn : (n:ℝ) ≤ 2*ρ*L^2)
    (hp : Arrives L t B k p) (hq : Arrives L t B k q) (hc : ∀ v, 1 ≤ H (p+v) + H (q+v)) :
    ENNReal.ofReal (L^2 * unitMass t B ^ (k+1)) *
      (entry j (k+1) h * part (planeLegs L j) (jump L h) (E ρ L h 1) n) ≤
      2 * block ρ L h j (k+1) n H := by
  rw [← old_sum,block,mul_left_comm (entry _ _ _) _ _,mul_left_comm _ ((n ! : ℝ≥0∞)⁻¹),
    mul_left_comm (2:ℝ≥0∞)]
  refine mul_le_mul_right ?_ ((n ! : ℝ≥0∞)⁻¹)
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have ha := cover_old ρ L h j σ hc
  refine (mul_le_mul_right (mul_le_mul_right ha _) _).trans ?_
  rw [mul_add,mul_add,two_mul]
  exact add_le_add (insert_sector hρ hL hh ht he hn σ p H hp)
    (insert_sector hρ hL hh ht he hn σ q H hq)

theorem covered_grid {T : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L) (hT : 0 < T)
    (hn : ((n+1:ℕ):ℝ) ≤ 2*ρ*L^2) (j : ℕ)
    (f : ℕ → ℝ≥0∞) {F : Record.Obs (n+1)} (hf : Record.UnitBound F)
    (he : ∀ π u, ENNReal.ofReal (F π u) = f (orbit π 0).card * H (∑ i, u i))
    (hk : k ≤ n) (hfk : f (k+1) = 1)
    (hp : Arrives L (1/T) B k p) (hq : Arrives L (1/T) B k q) (hc : ∀ v, 1 ≤ H (p+v) + H (q+v)) :
    ENNReal.ofReal (L^2 * unitMass (1/T) B ^ (k+1)) *
      (ENNReal.ofReal (Real.exp (-(((k+1:ℕ):ℝ) * (2*Real.pi/T)))) * gridPart (disk ρ) L T 1 j (n-k)) ≤
      2 * (((n+1:ℕ) : ℝ≥0∞) * ENNReal.ofReal (Record.score L (Tag.grid ρ L T j (n+1)) F)) := by
  let h := 1/T/((j:ℝ)+1)
  have ha : ((n-k:ℕ):ℝ) ≤ 2*ρ*L^2 := (Nat.cast_le.mpr (by omega : n-k ≤ n+1)).trans hn
  have hb := cover_sector hρ hL (show 0 < h by unfold h; positivity) (one_div_pos.mpr hT)
    (j := j) (by unfold h; field_simp) ha hp hq hc
  rw [show h = 1/T/((j:ℝ)+1) by rfl,entry_eq hT] at hb
  exact hb.trans (mul_le_mul_right (score_pick ρ (one_pos.trans_le hL) hT j f H hf he hk hfk) _)

end BoseGas2D.Gas.Tube
