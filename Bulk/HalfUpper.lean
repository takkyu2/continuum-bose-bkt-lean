module

public import Bulk.HalfScale
public import Bulk.HalfFinite

/-! # Upper bound of one half for the two-particle same-cycle probability -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace Bulk.Half

lemma finish {x a j ε : ℝ} {n : ℕ} (hε : 0 < ε)
    (hN : (2:ℝ) ≤ ((n+1:ℕ):ℝ)) (hn : 1 ≤ ε*((n+1:ℕ):ℝ)/8)
    (hj : j ≤ ε*((n+1:ℕ):ℝ)/8) (ha : a ≤ 1+ε/8)
    (h : 2 * n * x + 3 * ((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) + j + 3 * ((n+1:ℕ):ℝ)*a) :
    x ≤ 1/2+ε := by
  push_cast at hN hn hj h
  have hn' : (0:ℝ) < n := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hN hε.le]

/-- Here D is the inverse mean spacing, up to fixed factors. The box, temperature
and strength constraints need not be reached in any particular order. -/
theorem uniform_test {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    pairProbability v L T n ≤ 1/2+ε ∧
    ∀ (F : Equiv.Perm (Fin (n+1)) → ℝ) (k : ℕ) (a : ℝ), Estimate F k a →
      k * boseMean v L T (n+1) (fun π _ => F π) ≤ a + ε*((n+1:ℕ):ℝ) / 2 := by
  obtain ⟨η,hη,hcost⟩ := choose_cost hε
  obtain ⟨u,hu,he⟩ := choose_space hε
  let k := max 1 ((2*u/η)^2)
  have hk : 1 ≤ k := le_max_left _ _
  obtain ⟨R,hR,hq⟩ := choose_time hη hk
  refine ⟨max R u,hR.trans (le_max_left _ _),fun v D L T n hv hD hL hT ht hi hl hn hn' => ?_⟩
  have hs : 0 ≤ D*strength v := mul_nonneg hD.le ENNReal.toReal_nonneg
  have h₀ := (mul_le_mul_of_nonneg_right (le_max_left R u) hT.le).trans ht
  have h₁ : T ≤ D^2 := (le_mul_of_one_le_left hT.le hR).trans h₀
  have h₂ : 1 ≤ D*L := hR.trans ((le_max_left R u).trans hl)
  obtain ⟨q,t,hp,hq,hk',hc⟩ := hq v D T hD hT h₀
    ((mul_le_mul_of_nonneg_right (le_max_left R u) hs).trans hi)
  obtain ⟨hN,hf,hj⟩ := size_controls hD hL hp hη hε hu he ((le_max_right R u).trans hl)
    ((le_max_right _ _).trans hk') hn
  refine ⟨finish hε hN hf hj hcost (finite_bound hv hL hT hD hη h₁ h₂ hn hn' hp hq hc),?_⟩
  intro F r a hF
  have h := test_bound hF hv hL hT hD hη h₁ h₂ hn hn' hp hq hc
  linarith [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α:=ℝ) (n+1))]

theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (v : Space → ℝ≥0∞) (D L T : ℝ) (n : ℕ), IsRepulsive v →
    0 < D → 0 < L → 0 < T → R*T ≤ D^2 → R*(D*strength v) ≤ 1 → R ≤ D*L →
    D^3*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*D^3*L^3 →
    pairProbability v L T n ≤ 1/2+ε := by
  obtain ⟨R,hR,h⟩ := uniform_test hε
  exact ⟨R,hR,fun v D L T n hv hd hl ht h₁ h₂ h₃ hn hn' =>
    (h v D L T n hv hd hl ht h₁ h₂ h₃ hn hn').1⟩

theorem fixed_upper {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
    0 < T → T ≤ A*d → K ≤ d*L^3 → d*L^3/2 ≤ ((n+1:ℕ):ℝ) →
    ((n+1:ℕ):ℝ) ≤ 2*d*L^3 → pairProbability v L T n ≤ 1/2+ε := by
  obtain ⟨R,hR,hr⟩ := upper hε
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
  refine hr v D L T n hv hD hl ht ?_ h₂ ?_ (by rwa [he]) (by rwa [he])
  · refine (mul_le_mul_of_nonneg_left ha hR'.le).trans ?_
    rw [← he]
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg D)]
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rwa [mul_pow,he]

end Bulk.Half
