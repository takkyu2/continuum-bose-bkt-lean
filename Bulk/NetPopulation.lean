module

public import Bulk.NetPane

/-! # Lower mass on every nonempty pruned tree -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net



open Block Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m : ℕ}
    {G : Network ι V b m} {E P R T : Finset ι} {x y : Point} {j k : ℕ}
    {S A : Finset Point} {p q a : ℝ}


lemma thick_mass {M : Mask} (ht : Thick b M) (hb : 24 ≤ b)
    (hx : M j x) : vol b j ≤ (2:ℝ)^j * (leaves b M j x).card := by
  have h : (b^3)^j ≤ 2^j * (leaves b M j x).card := by
    induction j generalizing x with
    | zero => simp [hx]
    | succ j ih =>
      have h0 : 24^3 ≤ b^3 := Nat.pow_le_pow_left hb _
      let C := (Node b x).filter (fun y => M j y)
      have h1 : b^3 ≤ 2 * C.card := by
        have he : b^3 ≤ C.card + 2 := ht.many hx
        omega
      have h2 : C.card * (b^3)^j ≤ 2^j * ∑ y ∈ Node b x, (leaves b M j y).card := by
        rw [Finset.mul_sum,← smul_eq_mul,← Finset.sum_const]
        exact (Finset.sum_le_sum fun y hy => ih (Finset.mem_filter.mp hy).2).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      rw [leaves_on b hx,Finset.card_biUnion (fun _ _ _ _ h => leaves_disjoint b M j h),
        pow_succ _ j, pow_succ 2 j]
      exact (Nat.mul_le_mul_left _ h1).trans (by linarith only [h2])
  unfold vol
  exact_mod_cast h

lemma wire_many {z : Point} (hz : z ∈ retained G R j x) :
    (m:ℝ) ≤ 2 * debit G R (fun _ => (1:ℝ)) z := by
  obtain ⟨g,hg⟩ := block_intact (show tree G R 0 z from leaf_good hz)
  let B := (Finset.univ : Finset (Port m)).filter fun i => G.label z (g,i) ∈ R
  have h : (m:ℝ) ≤ 2 * B.card := by
    exact_mod_cast active_thick G R z hg (B := Finset.univ) (by simp [Port];omega)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [debit,ite_eq_left (kept_primary hz),Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun g => ∑ i : Port m, if G.label z (g,i) ∈ R then (1:ℝ) else 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num) (Finset.mem_univ g))
  simp [B]

def boost (j : ℕ) : ℝ := 64 * (2:ℝ)^j

lemma boost_ge (j : ℕ) : 1 ≤ boost j := by
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
  unfold boost; linarith

lemma pool_lower (hb : 24 ≤ b) (hx : tree G R j x) :
    cap b m j ≤ boost j * (pool G R j x).card := by
  have h := Finset.sum_le_sum (fun z (hz : z ∈ retained G R j x) => wire_many hz)
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,debit_sum (fun _ hz => kept_primary hz),
    Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have he : vol b j ≤ 2^j * ((retained G R j x).card:ℝ) := thick_mass (tree_thick G R) hb hx
  unfold cap boost pool
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^j)]

lemma pool_nonempty (h : (pool G R j x).Nonempty) : tree G R j x := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hz,_⟩ := labels_mem.mp (Finset.mem_inter.mp hi).1
  exact leaves_mem hz

end Bulk.Net
