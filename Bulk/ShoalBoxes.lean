module

public import Bulk.ShoalLimit

/-! # Uniform bound for the number of nearby boxes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma boxes (ht : 0 < t) (hd : 0 < d) (hb : 32 ≤ d*t*√t)
    (hs : √t ≤ L) (hr : √t ≤ D) (m : ℕ) (hm : 32*d*D^3 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ L/k ≤ √t ∧ 2*capacity L D k ≤ m := by
  have ht' := Real.sqrt_pos.mpr ht
  have hL := ht'.trans_le hs
  have hD := ht'.trans_le hr
  let k := ⌈L/√t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hl : L/√t ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 2*(L/√t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ L/√t by positivity),
      (one_le_div ht').mpr hs]
  refine ⟨k,hk,(div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
    (by rw [mul_comm];exact (div_le_iff₀ ht').mp hl),?_⟩
  have hw : D/(L/k) ≤ 2*(D/√t) := by
    calc D/(L/k) = (k:ℝ)*(D/L) := by field_simp
         _ ≤ 2*(L/√t)*(D/L) := by gcongr
         _ = 2*(D/√t) := by field_simp
  have he : 2*(⌈D/(L/k)⌉₊:ℝ) + 1 ≤ 7*(D/√t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D/(L/k) by positivity),
      (one_le_div ht').mpr hr]
  have hq : 2*(2*(⌈D/(L/k)⌉₊:ℝ)+1)^3 ≤ m := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_ hm)
    rw [mul_pow,div_pow,show (√t)^3 = t*√t by rw [pow_succ,Real.sq_sqrt ht.le],
      ← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ D^3 by positivity),
      show 0 ≤ D^3 by positivity]
  unfold capacity
  exact_mod_cast hq

end Bulk.Shoal
