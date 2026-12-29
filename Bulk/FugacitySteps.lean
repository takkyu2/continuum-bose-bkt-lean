module

public import Bulk.RatioScan

/-! # Exact consecutive products and backwards control -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset AddOne
variable {Z : ℕ → ℝ} {k n m N B i : ℕ} {V δ q x z a C D : ℝ}

lemma block (hz : ∀ i, 0 < Z i) (n k : ℕ) :
    Z n / Z (n+k) = ∏ j ∈ range k, step Z (n+j) := by
  induction k with
  | zero => simp [(hz n).ne']
  | succ k ih =>
    rw [prod_range_succ,← ih,step,← Nat.add_assoc]
    field_simp [(hz _).ne']

lemma block_end (hz : ∀ i, 0 < Z i) (hk : k ≤ n) :
    Z (n-k) / Z n = ∏ j ∈ range k, step Z (n-k+j) := by
  rw [← block hz, Nat.sub_add_cancel hk]

lemma block_cap (hz : ∀ i, 0 < Z i) (hk : k ≤ n)
    (h : ∀ j, j < k → step Z (n-k+j) ≤ z) :
    Z (n-k) / Z n ≤ z^k := by
  rw [block_end hz hk]
  refine le_trans (Finset.prod_le_prod₀ (g:=fun _ => z) ?_ ?_) ?_
  · exact fun _ _ => div_nonneg (hz _).le (hz _).le
  · exact fun j hj => h j (mem_range.mp hj)
  · simp

lemma backwards (hz : ∀ i, 0 < Z i) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hs : slow Z δ (n+1)) (hB : B ≤ n+1)
    (hb : q + B*δ ≤ step Z n) (hi : i < B) :
    q^(i+1) ≤ Z (n-i)/Z (n+1) := by
  have hh : n+1-(i+1) = n-i := by omega
  rw [← hh,block_end hz (by omega : i+1 ≤ n+1)]
  refine le_trans ?_ (Finset.prod_le_prod₀ (f:=fun _ => q) (fun _ _ => hq) ?_)
  · simp
  · intro j hj
    have h := mem_range.mp hj
    have he := climb hs (k:=n) (n:=n+1-(i+1)+j) (by omega) le_rfl
    have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (by omega : n-(n+1-(i+1)+j) ≤ B) : ((n-(n+1-(i+1)+j):ℕ):ℝ) ≤ B) hδ
    linarith

end Bulk.Fugacity
