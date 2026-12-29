module

public import Bulk.SurfCanon

/-! # Canonical renewal identity with one arbitrary free link -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open BoseGas2D.Gas

def loop (L : ℝ) (M : Space → Space → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ X : Fin k → Space, links M (finRotate k) X ∂law (Half.box L) (Fin k)

lemma canon_zero (L : ℝ) (M : Space → Space → ℝ≥0∞) : canon L M 0 = 1 := by
  simp [canon,links,law,lintegral_const,Measure.pi_empty_univ]

lemma canon_eq {M : Space → Space → ℝ≥0∞} (hm : Measurable (Function.uncurry M))
    (L : ℝ) (n : ℕ) :
    canon L M n = (n ! : ℝ≥0∞)⁻¹ *
       ∫⁻ X, ∑ π : Perm (Fin n), links M π X ∂law (Half.box L) (Fin n) := by
  rw [canon,lintegral_finsetSum _ (fun π _ => measurable_links hm π)]

lemma recurse {M : Space → Space → ℝ≥0∞} (hm : Measurable (Function.uncurry M))
    (L : ℝ) (n : ℕ) :
    (n:ℝ≥0∞) * canon L M n =
      ∑ k ∈ Icc 1 n, loop L M k * canon L M (n-k) := by
  have hh := sorted_by_loop (ν:=Half.box L) hm (fun _ _ _ _ => 1)
    (fun _ _ _ => measurable_const) (by intros;rfl) n
  simp only [mul_one] at hh
  rw [canon_eq hm]
  refine hh.trans (sum_congr rfl fun k _ => ?_)
  rw [lintegral_mul_const _ (measurable_fun_sum _ (fun σ _ => measurable_links hm σ)),
    canon_eq hm,loop]
  unfold law
  ring

end Bulk.Surf
