module

public import Bulk.NetUsage
public import Bulk.NetBudget

/-! # The bounded absorption potential and its energy on the box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


def clamp (t : ℝ) := max 0 (min t 1)

lemma clamp_id {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : clamp t = t := by
  rw [clamp,min_eq_left ht',max_eq_right ht]

lemma clamp_mem (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_sq (t u : ℝ) : (clamp t - clamp u)^2 ≤ (t-u)^2 := by
  rw [← sq_abs,← sq_abs (t-u)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  unfold clamp
  rw [abs_le]
  have hm (r : ℝ) : max 0 (min r 1) = if r ≤ 0 then 0 else if r ≤ 1 then r else 1 := by
    split_ifs with h k
    · exact max_eq_left ((min_le_left _ _).trans h)
    · rw [min_eq_left k,max_eq_right (le_of_not_ge h)]
    · rw [min_eq_right (le_of_not_ge k),max_eq_right zero_le_one]
  rw [hm,hm]
  split_ifs <;> constructor <;> linarith [le_abs_self (t-u),neg_le_abs (t-u)]

lemma bounded_return (G : Network ι V b m)
    (hm : 0 < mass G.weight P R) (ht : T ⊆ P) :
    ∃ φ : V → ℝ, (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) ∧
      variation G.tail G.ref R φ + (∑ i ∈ P, φ (G.tail i)^2) ≤ 9 * T.card ∧
      (∀ i ∈ R, φ (G.tail i) = field G.weight P R (fun π => ink π P T) i) := by
  obtain ⟨φ,he,hf⟩ := G.uniform.absorption hm ht G.fixed
  have hb (i : ι) (hi : i ∈ R) : clamp (φ (G.tail i)) = φ (G.tail i) := by
    rw [hf i hi]
    have hu := slice_unit G.unit.nn hm
    exact clamp_id (hu.nonneg (fun π => (ink_mem π P T i).1)) (hu.bound fun π => (ink_mem π P T i).2)
  obtain ⟨τ,_,hr⟩ := slice_witness hm
  have hp : P ⊆ R := (active_eq_iff.mp hr).1
  refine ⟨clamp ∘ φ, fun _ => clamp_mem _, le_trans ?_ he, fun i hi =>
    (hb i hi).trans (hf i hi)⟩
  exact add_le_add (Finset.sum_le_sum fun i _ => clamp_sq _ _)
    (Finset.sum_le_sum fun i hi => by simp only [Function.comp_apply,hb i (hp hi),le_refl])

def miss (G : Network ι V b m) (j : ℕ) (x : Point) (S : Finset Point) (R : Finset ι) :=
  ∑ z ∈ S, mark (z ∉ retained G R j x)

lemma miss_nn (G : Network ι V b m) (j : ℕ) (x : Point) (S : Finset Point) (R : Finset ι) :
    0 ≤ miss G j x S R := Finset.sum_nonneg fun _ _ => mark_nn _

lemma Rare.expect_miss {K : ℕ} (h : Rare G (sites G j x) p P) (hb : Budget b m a p q K)
    (hs : S ⊆ sites G j x) :
    avg G.weight (fun π => miss G j x S (active π P)) ≤ S.card * (2*q) := by
  unfold miss
  rw [avg_sum _ S (fun z π => mark (z ∉ retained G (active π P) j x))]
  exact (Finset.sum_le_sum (fun _ hz => h.lost hb (hs hz))).trans (by simp)

end Bulk.Net
