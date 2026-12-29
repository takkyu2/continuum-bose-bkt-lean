module

public import Bulk.EwensPhysical

/-! # The Ewens sampling law in terms of the actual canonical permutation -/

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

lemma ref_eq (F : RelationTest (Fin k)) :
    reference F = (∑ σ : Perm (Fin k), F σ.SameCycle) / (k.factorial:ℝ) := by
  simp only [reference,avg,flat,Fintype.card_perm,Fintype.card_fin,← mul_sum,div_eq_inv_mul]

lemma sample_eq (F : RelationTest (Fin k)) (π : Perm (Fin (n+1))) :
    expectation (flat _) F π =
    (∑ s : Fin k → Fin (n+1), F (fun a b => π.SameCycle (s a) (s b))) / ((n+1:ℕ):ℝ)^k := by
  simp only [expectation,avg,iid,prodLaw,flat,observe,prod_const,card_univ,
    Fintype.card_fin,inv_pow,← mul_sum,div_eq_inv_mul]

theorem finite (k : ℕ) {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (hi : 0 < strength v)
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∃ d₀ K : ℝ, 0 < d₀ ∧ 1 ≤ K ∧ ∀ (d L T : ℝ) (n : ℕ), 0 < d → d ≤ d₀ → 0 < L →
      0 < T → T ≤ A*d → K ≤ Real.sqrt (strength v*d)*L →
      d*L^3/2 ≤ ((n+1:ℕ):ℝ) → ((n+1:ℕ):ℝ) ≤ 2*d*L^3 →
      ∀ F : (Fin k → Fin k → Prop) → ℝ, (∀ R, 0 ≤ F R ∧ F R ≤ 1) →
      |boseMean v L T (n+1) (fun π _ =>
        (∑ s : Fin k → Fin (n+1), F (fun a b => π.SameCycle (s a) (s b))) / ((n+1:ℕ):ℝ)^k)
        - (∑ σ : Perm (Fin k), F σ.SameCycle) / (k.factorial:ℝ)| ≤ ε := by
  obtain ⟨D,K,hD,hK,h⟩ := fixed (Fin k) hv hi hA he
  refine ⟨D,K,hD,hK,fun d L T n hd hd' hl ht ha hk hn hn' F hF => ?_⟩
  have ht' := h d L T n hd hd' hl ht ha hk hn hn' F hF
  simpa only [physical,sample_eq,ref_eq] using ht'

end Bulk.Ewens
