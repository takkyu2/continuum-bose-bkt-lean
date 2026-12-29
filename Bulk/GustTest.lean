module

public import Bulk.GustBound
public import Bulk.GalePhysical

/-! # Poisson–Dirichlet lengths under the directional winding weight -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gust
open MeasureTheory Cut Bulk.Vector Half.Flux
open scoped ENNReal Nat

variable {n k : ℕ} {v : Space → ℝ≥0∞} {L T d t r A ε c η M δ : ℝ} {z : Space}

open PD

def TestFamily (F : Wind → (ℕ → ℝ) → ℝ) := ∀ w, PD.Test (F w) 1

variable {F : Wind → (ℕ → ℝ) → ℝ}

lemma multiply {z₀ : Wind} (hF : PD.Test (F z₀) 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    PD.Test (fun x => c * F z₀ x) 1 := by
  refine ⟨zero_le_one,fun hx => ⟨mul_nonneg hc.1 (hF.value hx).1,
    (mul_le_of_le_one_right hc.1 (hF.value hx).2).trans hc.2⟩,?_⟩
  intro f g hf hg
  rw [← mul_sub,abs_mul,abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans (hF.lip hf hg)

lemma pd_range {f : (ℕ → ℝ) → ℝ} (hf : PD.Test f 1) : 0 ≤ pdOne f ∧ pdOne f ≤ 1 := by
  have h (u) : 0 ≤ PD.observe f u ∧ PD.observe f u ≤ 1 := hf.value (sticks_profile u).sorted
  refine ⟨integral_nonneg fun u => (h u).1,?_⟩
  have h1 := integral_mono hf.integrable (integrable_const (1:ℝ)) (fun u => (h u).2)
  simpa only [pdOne,integral_const,probReal_univ,one_smul] using h1

lemma pd_scale (c : ℝ) (f : (ℕ → ℝ) → ℝ) :
    pdOne (fun x => c * f x) = c * pdOne f := by
  unfold pdOne PD.observe
  rw [integral_const_mul]

theorem joint (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ z : Space, ‖z‖ = 1 → ∀ F, TestFamily F →
      |mean (n:=n+1) v L T (tilt L T z (fun w π => F w (ranked π))) -
        mean (n:=n+1) v L T (tilt L T z (fun w _ => pdOne (F w)))| ≤ ε := by
  let M := 24 * Real.exp 1 / ε
  have hm : 0 < M := by unfold M; positivity
  let η := ε/(2*M)
  have hη : 0 < η := by unfold η;positivity
  have htot : M*η + 12 * Real.exp 1 / M = ε := by
    unfold η M
    field_simp
    ring
  obtain ⟨D,K,hD,hK,h⟩ := Gale.converge hv hi hA hη
  refine ⟨D,K,hD,hK,fun d L T n hd hd' hl ht ha hb hn hn' z hz F hF => ?_⟩
  have hG : Good (n:=n+1) (fun w π => F w (ranked π)) :=
    fun w π => (hF w).value (cell_mass (BoseGas2D.Gas.orbit π)).sorted
  have hH : Good (n:=n+1) (fun w _ => pdOne (F w)) := fun w _ => pd_range (hF w)
  have h' := h d L T n hd hd' hl ht ha hb hn hn'
    (fun w x => clip M (square L T (n+1) z w) * F w x)
    (fun w => multiply (hF w) (clip_range hm (square_nn ht _ _ _)))
  simp only [pd_scale] at h'
  exact (pass hm (truncate hv hl ht (Nat.succ_pos _) hz hG hm)
    (truncate hv hl ht (Nat.succ_pos _) hz hH hm) h').trans_eq htot

end Bulk.Gust
