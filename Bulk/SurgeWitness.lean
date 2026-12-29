module

public import Bulk.SurgeProduct
public import Bulk.PillarProgram

/-! # One binary witness in each failed disjoint box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open Block Wire Route Classical
open scoped ENNReal

variable {S T U : Finset Point} {b k i j l m t : ℕ} {x : Point}
    {p q c d : ℝ} {f g : (Point → Prop) → ℝ}

abbrev chosen (b : ℕ) (X : Point → Prop) := prune b allSites X

def fault (b j : ℕ) (x : Point) (X : Point → Prop) := Pillars.loss (chosen b X j) x

lemma fault_nn (b j : ℕ) (x : Point) (X : Point → Prop) : 0 ≤ fault b j x X :=
  Pillars.loss_nn _ _

lemma one_box (hb : 1 ≤ b) (hp : 0 ≤ p) (hq : (b:ℝ)^6 * p ≤ q)
    (j : ℕ) (x : Point) :
    Rate (descend b j x) p (fault b j x) (q^(2^j : ℕ)) := by
  let A := (choices b j x).filter fun T => Sample b j x T
  have ha : A.card ≤ (b^6)^(2^j) := by
    refine (Finset.card_filter_le _ _).trans ((choices_card _ _ _).trans ?_)
    exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
  have hT (T) (hT : T ∈ A) := (Finset.mem_filter.mp hT).2
  have h := Rate.sum (A := A) (F := fun T X => test X T) (u := fun T => p^T.card)
    (fun T ht => Rate.basic (hT T ht).2.2.2 p)
  refine h.inflate (Finset.Subset.refl _) ?_ (fault_nn _ _ _) ?_
  · rw [Finset.sum_congr rfl (fun T ht => congrArg (fun n : ℕ => p^n) (hT T ht).2.2.1),
      Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show (A.card:ℝ) ≤ ((b:ℝ)^6)^(2^j) by exact_mod_cast ha) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hq _
  · intro X
    unfold fault Pillars.loss
    split
    · exact Finset.sum_nonneg fun _ _ => mark_nn _
    next he =>
      obtain ⟨T,ht,_,hbad⟩ := discarded (show allSites j x from trivial) he
      exact le_trans (mark_true hbad).ge
        (Finset.single_le_sum (f := test X) (fun _ _ => mark_nn _)
          (show T ∈ A from Finset.mem_filter.mpr ⟨ht.1,ht⟩))

def number (b l j : ℕ) (X : Point → Prop) :=
  ∑ x ∈ descend b l 0, fault b j x X

lemma exp_fault (b j : ℕ) (x : Point) (X : Point → Prop) :
    Real.exp (fault b j x X / 2) ≤ 1 + fault b j x X := by
  unfold fault Pillars.loss
  split
  · simp
  rw [← neg_neg ((1:ℝ)/2),Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [Real.add_one_le_exp (- (1 / 2))]

lemma many_boxes (hb : 1 ≤ b) (hp : 0 ≤ p) (hq : (b:ℝ)^6 * p ≤ q)
    (l j : ℕ) :
    Rate (region b (l+j)) p (fun X => Real.exp (number b l j X / 2))
      (Real.exp (vol b l * q^(2^j : ℕ))) := by
  have h := Rate.prod (A := descend b l 0) (F := fun x X => 1 + fault b j x X)
    (u := fun _ => 1 + q^(2^j : ℕ)) (B := descend b j)
    (fun x _ => (Rate.one _ _).add (one_box hb hp hq j x)) hp
    (fun _ _ h => descend_disjoint b j h)
  rw [region,descend_add]
  refine h.inflate (Finset.Subset.refl _) ?_ (fun _ => (Real.exp_pos _).le) ?_
  · have hn : 0 ≤ q := le_trans (by positivity) hq
    rw [Finset.prod_const,← cast_size b l 0, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (q^(2^j : ℕ))]
  · intro X
    rw [number,Finset.sum_div,Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun x _ => exp_fault _ _ x _

end Bulk.Surge
