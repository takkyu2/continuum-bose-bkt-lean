module

public import Bulk.GaleBase

/-! # Asymptotic independence of total winding and every finite sample partition -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gale
open Wire Classical Finset Function Ewens Half.Flux
open scoped ENNReal

variable {J : Type} [Fintype J] [DecidableEq J] {n k : ℕ}
    {v : Space → ℝ≥0∞} {L T d A ε c η M δ : ℝ}

theorem upper (J : Type) [Fintype J] [DecidableEq J]
    (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : Wind → RelationTest J, (∀ w, Bounded (F w)) → (∀ w, reference (F w) = 1/2) →
      mean v L T (sample F n) ≤ 1/2+ε := by
  have hw := weight_nn J
  let c := ε/(2*(Ewens.weight J+1))
  have hc : 0 < c := by unfold c; positivity
  have hcost : Ewens.weight J*c ≤ ε/2 := by
    have h1 : c * (2*(Ewens.weight J+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨M,hM,hest⟩ := estimate J hc
  let β := Ewens.weight J / c
  have hβ : 0 ≤ β := div_nonneg hw hc.le
  let η := ε/(2*(β+M/2))
  have hη : 0 < η := by unfold η;positivity
  have hη' : η * (2*(β+M/2)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨d₁,Q,hd₁,hQ,htest⟩ := Half.Flux.fixed_test hv hA hη
  obtain ⟨d₂,K,hd₂,hK,hpair⟩ := Bright.fixed hv hi hA hη
  obtain ⟨d₃,hd₃,hs⟩ := Pearl.box hv hi one_pos (K:=2*Q) (by linarith)
  refine ⟨min (min d₁ d₂) d₃,K,by positivity,hK,fun d L T n hd hd' hl ht ha hk hn hn' => ?_⟩
  obtain ⟨⟨ha₁,ha₂⟩,ha₃⟩ := (show (d ≤ d₁ ∧ d ≤ d₂) ∧ d ≤ d₃ by simpa only [le_min_iff] using hd')
  have hsize := (hs d L n hd ha₃ hl (hK.trans hk) hn hn').2
  have hbox : Q ≤ d*L^3 := by linarith
  have hN : 0 < n := by
    have : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by linarith
    have : 2 ≤ n+1 := by exact_mod_cast this
    omega
  have hlow : 1/2-η ≤ Pearl.mean v L T n (fun t => t) := by
    have h := (abs_le.mp (hpair d L T n hd ha₂ hl ht ha hk hn hn')).1
    exact le_trans (by linarith) (Ribbon.pair_tag hv hl ht hN)
  intro F hF hr
  have ht' := htest d L T n hd ha₁ hl ht ha hbox hn hn' _ (M⁻¹ *
    (((n+1:ℕ):ℝ) * (1/2 + Ewens.weight J*c + Ewens.weight J/c/2)))
    (test_cut hF n c M) (fun w => by
      simpa only [Ewens.limit,hr w] using hest (hF w) n)
  rw [test_mean hv hl ht hF] at ht'
  have h₁ := drop_cost (N:=((n+1:ℕ):ℝ)) (a:=1/2) (b:=Ewens.weight J*c)
    (y:=mean v L T (sample F n)) (by positivity) hM hlow hβ ht'
  linarith only [h₁,hcost,hη']

lemma other_mean {F : Wind → RelationTest J} (hv : IsRepulsive v) (hl : 0 < L) (ht : 0 < T)
    (hF : ∀ w, Bounded (F w)) (n : ℕ) :
    mean v L T (sample (fun w => other (F w)) n) = 1 - mean v L T (sample F n) := by
  rw [eq_sub_iff_add_eq,← Half.Flux.add hv hl ht (sample_bounded (fun w => other_bound (hF w)) n)
    (sample_bounded hF n)]
  have he (w) (π : Perm (Fin (n+1))) :
      sample (fun w => other (F w)) n w π + sample F n w π = 1 := by
    unfold sample expectation Ewens.observe other
    rw [← avg_add]
    simp only [sub_add_cancel,(iid_unit J (flat_unit (Fin (n+1)))).const]
  simp only [he,mean_const hv hl ht]

theorem joint (J : Type) [Fintype J] [DecidableEq J]
    (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : Wind → RelationTest J, (∀ w, Bounded (F w)) →
      |mean v L T (sample F n) - mean (n:=n+1) v L T (fun w _ => reference (F w))| ≤ ε := by
  obtain ⟨d₀,K,hd₀,hK,h⟩ := upper J hv hi hA (half_pos he)
  refine ⟨d₀,K,hd₀,hK,fun d L T n hd hd' hl ht ha hb hn hn' F hF => ?_⟩
  have h₁ := h d L T n hd hd' hl ht ha hb hn hn' _ (centre_bounded hF) (centre_ref F)
  have h₂ := h d L T n hd hd' hl ht ha hb hn hn' _
    (fun w => other_bound (centre_bounded hF w)) (fun w => by rw [ref_other,centre_ref];norm_num)
  rw [other_mean hv hl ht (centre_bounded hF)] at h₂
  rw [centre_mean hv hl ht hF] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Bulk.Gale
