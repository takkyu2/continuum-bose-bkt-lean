module

public import Bulk.RotorFixed
public import Bulk.ManyLinear
public import Bulk.WindEvent

/-! # Lower bounds for any event containing one accessible winding -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open Classical Winding
open scoped ENNReal

lemma one_le_event {v : Space → ℝ≥0∞} {L T : ℝ} (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) {w : Fin 3 → ℤ} {E : Set (Fin 3 → ℤ)} (hw : w ∈ E) :
    windProb v L T n w ≤ sectorMean v L T n E (fun _ => 1) := by
  have hp : prob v L T (n:=n) (fun _ u => ∑ i, u i = w) = windProb v L T n w := by
    unfold prob windProb
    congr 1
    funext π u
    by_cases h : ∑ i, u i = w <;> simp [h]
  have hq : prob v L T (n:=n) (fun _ u => ∑ i, u i ∈ E) =
      sectorMean v L T n E (fun _ => 1) := by
    simp only [prob,sectorMean,one_mul]
  rw [← hp,← hq]
  have he := prob_subadditive hv hL hT (n:=n) (F:=fun _ u => ∑ i, u i = w)
    (G:=fun _ u => ∑ i, u i ∈ E) (H:=fun _ _ => False)
    (fun _ _ he => Or.inl (he.symm ▸ hw))
  have h0 : prob v L T (n:=n) (fun _ _ => False) = 0 := by simp [prob,boseMean]
  rwa [h0,add_zero] at he

lemma exponential_threshold {D d T a c C b : ℝ} (hD : 0 < D) (hd : 0 < d) (hT : 0 < T)
    (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℝ, ∀ L : ℝ, 1 ≤ L → L₀ ≤ L →
      2 * Real.exp (-(D * (b*L)^(23/22:ℝ))) ≤
        c * Real.exp (-(C*(a*(d*L/T))^2/(d*L/T))) / (Real.sqrt (d*L/T))^3 := by
  let F := D * (b*T/d)^(23/22:ℝ)
  have hF : 0 < F := by unfold F;positivity
  refine ⟨max 1 (((2/c+C*0+3+C*a^2)/F)^22)*T/d,fun L hL hl => ?_⟩
  have hL0 := one_pos.trans_le hL
  rw [div_le_iff₀ hd,mul_comm L,← le_div_iff₀ hT] at hl
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  have h := Pinned.absorption hF hc hC (le_refl 0) h₁ h₂
  rw [show F*(d*L/T)^(23/22:ℝ) = D*(b*L)^(23/22:ℝ) by
        unfold F
        rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
        congr 2;field_simp,
    zero_add,← mul_div_assoc] at h
  exact h

end Bulk.Roll
