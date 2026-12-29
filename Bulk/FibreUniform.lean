module

public import Bulk.FibreTime
public import Bulk.FibreTest

/-! # Uniform comparison for prescribed winding at low temperature -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


theorem uniform_test {M : ℝ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    ∀ w : Wind, 0 < windProb v L T (n+1) w →
    windProb v L T n 0 ≤ M * windProb v L T (n+1) 0 →
    windProb v L T (n+1) 0 ≤ M * windProb v L T (n+1) w →
    ∀ (F : Perm (Fin (n+1)) → ℝ) (k : ℕ) (a : ℝ), Estimate F k a →
      k * cond v L T w F ≤ a + ε*((n+1:ℕ):ℝ) / 2 := by
  have hM' := one_pos.trans_le hM
  let e := ε / (8*M)
  have hE : 0 < e := by unfold e;positivity
  have heM : e*M = ε/8 := by unfold e;field_simp
  obtain ⟨η,hη,hcost⟩ := factor hE
  obtain ⟨u,hu,he⟩ := choose_space hε
  let k := max 1 ((2*u/η)^2)
  have hk : 1 ≤ k := le_max_left _ _
  obtain ⟨R,hR,hq⟩ := refine_time hη hk hM
  refine ⟨max R u,hR.trans (le_max_left _ _),fun v D L T n hv hD hL hT ht hi hl hn hn' => ?_⟩
  have hs : 0 ≤ D*strength v := mul_nonneg hD.le ENNReal.toReal_nonneg
  have h₀ := (mul_le_mul_of_nonneg_right (le_max_left R u) hT.le).trans ht
  have h₁ : T ≤ D^2 := (le_mul_of_one_le_left hT.le hR).trans h₀
  have h₂ : 1 ≤ D*L := hR.trans ((le_max_left R u).trans hl)
  obtain ⟨q,t,hp,hq,hk',hc⟩ := hq v D T hD hT h₀
    ((mul_le_mul_of_nonneg_right (le_max_left R u) hs).trans hi)
  obtain ⟨_,_,hj⟩ := size_controls hD hL hp hη hε hu he ((le_max_right R u).trans hl)
    ((le_max_right _ _).trans hk') hn
  intro w hw hr₀ hrw F r a hF
  have h := test_bound hF hv hL hT hD hη h₁ h₂ hn hn' hp hq hM' hw hr₀ hrw hc (by positivity) hE hcost
  rw [heM] at h
  linarith only [hj,h]

theorem fixed_test {M : ℝ} (hM : 1 ≤ M) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
    0 < T → T ≤ A*d → K ≤ d*L^3 → d*L^3/2 ≤ ((n+1:ℕ):ℝ) →
    ((n+1:ℕ):ℝ) ≤ 2*d*L^3 → ∀ w : Wind, 0 < windProb v L T (n+1) w →
    windProb v L T n 0 ≤ M * windProb v L T (n+1) 0 →
    windProb v L T (n+1) 0 ≤ M * windProb v L T (n+1) w →
    ∀ (F : Perm (Fin (n+1)) → ℝ) (k : ℕ) (a : ℝ), Estimate F k a →
    k * cond v L T w F ≤ a + ε*((n+1:ℕ):ℝ)/2 := by
  obtain ⟨R,hR,hr⟩ := uniform_test hM hε
  have hR' := one_pos.trans_le hR
  have hi : 0 ≤ strength v := ENNReal.toReal_nonneg
  let B := R * (A + strength v)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(1/B)^3,R^3,by positivity,one_le_pow₀ hR,fun d L T n hd hd' hl ht ha hbox hn hn' => ?_⟩
  let D := d ^ (((3:ℕ):ℝ)⁻¹)
  have hD : 0 < D := by unfold D; positivity
  have he : D^3 = d := Real.rpow_inv_natCast_pow hd.le (by decide)
  have hw : D ≤ 1/B := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    (by positivity) (he.le.trans hd')
  rw [le_div_iff₀ hB] at hw
  unfold B at hw
  have h₁ : R * (D*A) ≤ 1 := by linarith [mul_nonneg (mul_pos hD hR').le hi]
  have h₂ : R * (D*strength v) ≤ 1 := by linarith [mul_pos (mul_pos hD hR') hA]
  have hsmall : R * T ≤ D^2 := by
    refine (mul_le_mul_of_nonneg_left ha hR'.le).trans ?_
    rw [← he]
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg D)]
  have hlarge : R ≤ D * L := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rwa [mul_pow,he]
  exact (hr v D L T n hv hD hl ht hsmall h₂ hlarge
    (by rwa [he]) (by rwa [he]))

end Bulk.Half.Fibre
