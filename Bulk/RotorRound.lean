module

public import Bulk.RotorTags

/-! # Finite approximations of invariant cost profiles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Finset Classical RelayShift

variable {z : Space} {a c : ℝ} {m n : ℕ} {f g : ℝ → ℝ}
open Set

def digits (n : ℕ) (x : ℝ) := ⌈x * (n+1 : ℝ)⌉₊

def readout (n k : ℕ) : ℝ := k / (n+1 : ℝ)

def approx (n : ℕ) (x : ℝ) : ℝ := readout n (digits n x)

lemma approx_lo (n : ℕ) (x : ℝ) : x ≤ approx n x :=
  (le_div_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr (Nat.le_ceil _)

lemma approx_hi (n : ℕ) {x : ℝ} (h : 0 ≤ x) :
    approx n x ≤ x + 1 / (n+1 : ℝ) := by
  unfold approx readout digits
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma measurable_digits (n : ℕ) : Measurable (digits n) := by
  unfold digits; fun_prop

lemma approx_finite (n : ℕ) (H : ℝ) : (approx n '' Set.Iic H).Finite := by
  refine ((finite_Iic (digits n H)).image (readout n)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨digits n x,Nat.ceil_mono (mul_le_mul_of_nonneg_right hx (by positivity)),rfl⟩

end Bulk.Roll
