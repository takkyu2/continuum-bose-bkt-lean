module

public import Bulk.ReefFraction

/-! # A weighted comparison valid for every permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open Finset
open scoped ENNReal Nat
variable {ι : Type} [DecidableEq ι] {π τ : Perm ι} {i : ι} {n k j : ℕ}

variable [Fintype ι] [Nonempty ι] {K : ℝ≥0∞} {Y f : ι → ℝ≥0∞} {a b : ℝ}

lemma minority (π : Perm ι) (k : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hm : ¬ Fintype.card ι ≤ 2*(longRows π k).card) (hy : ∀ i, K ≤ Y i) :
    ENNReal.ofReal (1+b) * (Fintype.card ι * K) ≤ ∑ i, fee π k i * Y i := by
  refine le_trans ?_ (paid_base π k hy)
  rw [← mul_assoc]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hm' : (Fintype.card ι:ℝ) ≤ 2*((longRows π k)ᶜ).card := by
    have he := card_add_card_compl (longRows π k)
    exact_mod_cast (show Fintype.card ι ≤ 2*((longRows π k)ᶜ).card by omega)
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (Fintype.card ι))]

theorem weighed (π : Perm ι) (k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hk : 4*b ≤ k*a) (h₀ : ∀ i, K ≤ f i)
    (h : ∀ i, (∑ l ∈ trail π i k, f l) + 2*K ≤ (trail π i k).card*K + 2*Y i)
    (hy : ∀ i, K ≤ Y i)
    (hf : Fintype.card ι ≤ 2*(longRows π k).card →
      ENNReal.ofReal (1+a) * ((longRows π k).card*K) ≤ ∑ i ∈ longRows π k, f i) :
    ENNReal.ofReal (1+b) * (Fintype.card ι * K) ≤ ∑ i, fee π k i * Y i := by
  by_cases hK : K = ∞
  · refine le_trans le_top (le_trans ?_ (paid_base π k hy))
    rw [hK,ENNReal.mul_top (by simp [Fintype.card_ne_zero])]
  by_cases hm : Fintype.card ι ≤ 2*(longRows π k).card
  · choose g hg using fun i => exists_add_of_le (h₀ i)
    exact majority π k ha hb hk hm hK hg h hy (hf hm)
  exact minority π k hb hb' hm hy

end Bulk.Reef
