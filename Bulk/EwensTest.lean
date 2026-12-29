module

public import Bulk.EwensCost
public import Bulk.HalfUpper

/-! # The compensated partition test meets the analytic heat-kernel comparison -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

theorem estimate (J : Type) [Fintype J] [DecidableEq J] (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ {F : RelationTest J}, Bounded F → ∀ n : ℕ,
      Half.Estimate (n:=n) (fun π => M⁻¹ * target c F π) 1
        (M⁻¹ * (((n+1:ℕ):ℝ)*limit c F)) := by
  obtain ⟨K,hK,h⟩ := pooled J
  let M := 1 + K + weight J + weight J / c / 2
  have hw := weight_nn J
  have hM : 0 < M := by unfold M;positivity
  refine ⟨M,hM,?_⟩
  intro F hF n
  apply Half.of_score
  · exact fun π => mul_nonneg (by positivity) (target_nn hF hc π)
  · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (limit_nn hF hc))
  intro V _ _ u
  obtain ⟨H,hH,hs⟩ := h u hF
  obtain ⟨G,hG,hg⟩ := normalize u hF hc hH hs hM
    (by unfold M;linarith) (by unfold M;linarith)
  refine ⟨G,hG,?_⟩
  simpa only [Fintype.card_fin] using hg

open scoped ENNReal
open Half (Estimate)

theorem fixed_test {v : Space → ℝ≥0∞} (hv : IsRepulsive v) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
    0 < T → T ≤ A*d → K ≤ d*L^3 → d*L^3/2 ≤ ((n+1:ℕ):ℝ) →
    ((n+1:ℕ):ℝ) ≤ 2*d*L^3 → ∀ F : Perm (Fin (n+1)) → ℝ, ∀ a : ℝ, Estimate F 1 a →
    boseMean v L T (n+1) (fun π _ => F π) ≤ a + ε*((n+1:ℕ):ℝ)/2 := by
  obtain ⟨R,hR,hr⟩ := Half.uniform_test hε
  have hR' := one_pos.trans_le hR
  have hi : 0 ≤ strength v := ENNReal.toReal_nonneg
  let B := R * (A + strength v)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(1/B)^3,R^3,by positivity,one_le_pow₀ hR,fun d L T n hd hd' hl ht ha hbox hn hn' F a hf => ?_⟩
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
  have bound := (hr v D L T n hv hD hl ht hsmall h₂ hlarge
    (by rwa [he]) (by rwa [he])).2 F 1 a hf
  simpa only [Nat.cast_one,one_mul] using bound

end Bulk.Ewens
