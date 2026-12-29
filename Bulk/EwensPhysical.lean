module

public import Bulk.EwensMean

/-! # Uniform control of all partition events for finitely many uniformly drawn particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open scoped ENNReal
variable {v : Space → ℝ≥0∞} {A : ℝ}

theorem fixed (J : Type) [Fintype J] [DecidableEq J]
    (hv : IsRepulsive v) (hi : 0 < strength v) (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : RelationTest J, Bounded F →
      |physical v L T n F - reference F| ≤ ε := by
  have hw := weight_nn J
  let c := ε/(2*(weight J+1))
  have hc : 0 < c := by unfold c; positivity
  have hcost : weight J*c ≤ ε/2 := by
    have h1 : c * (2*(weight J+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨M,hM,hest⟩ := estimate J hc
  let β := weight J / c
  have hβ : 0 ≤ β := div_nonneg hw hc.le
  let η := ε/(2*(β+M/2))
  have hη : 0 < η := by unfold η;positivity
  have hη' : η * (2*(β+M/2)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨d₁,Q,hd₁,hQ,htest⟩ := fixed_test hv hA hη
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
  have aux (F : RelationTest J) (hF : Bounded F) :
      physical v L T n F ≤ reference F + ε := by
    have ht' := htest d L T n hd ha₁ hl ht ha hbox hn hn' _ _ (hest hF n)
    rw [mean_target hv hl ht,limit] at ht'
    have h₁ := drop_cost (N:=((n+1:ℕ):ℝ)) (a:=reference F) (b:=weight J*c)
      (y:=physical v L T n F) (by positivity) hM hlow hβ ht'
    linarith only [h₁,hcost,hη']
  intro F hF
  have h₂ := aux _ (other_bound hF)
  rw [physical_other hv hl ht,ref_other] at h₂
  exact abs_le.mpr ⟨by linarith,sub_le_iff_le_add'.mpr (aux _ hF)⟩

end Bulk.Ewens
