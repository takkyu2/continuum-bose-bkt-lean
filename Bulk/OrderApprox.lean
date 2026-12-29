module

public import Bulk.OrderVariance

/-! # Approximating ranked masses by sampling, with a bound in terms of small blocks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Ewens (iid flat flat_unit iid_unit)
variable [Fintype ι] [Nonempty ι] {o : ι → V} {C : V}

lemma large (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (hd : 0 < δ) (hk : (Fintype.card J:ℝ)⁻¹ ≤ δ^3) (h : δ ≤ mass o C) :
    avg (iid J (flat ι)) (fun s => |mass o C - mass (o ∘ s) C|) ≤ δ * mass o C := by
  apply le_of_sq_le_sq _ (mul_nonneg hd.le (mass_nn _ _))
  have he := (iid_unit J (flat_unit ι)).sq (fun s => |mass o C - mass (o ∘ s) C|)
  simp only [sq_abs] at he
  have h1 := he.trans (empirical_var J o C)
  have h2 := hk.trans (show δ^3 ≤ δ^2*mass o C by rw [pow_succ];gcongr)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mass_nn _ _)).trans_eq (by ring))

lemma absolute (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (hd : 0 < δ) (hk : (Fintype.card J:ℝ)⁻¹ ≤ δ^3) (o : ι → V) (C : V) :
    avg (iid J (flat ι)) (fun s => |mass o C - mass (o ∘ s) C|) ≤
      δ * mass o C + 2 * (mass o C * mark (mass o C ≤ δ)) := by
  by_cases h : mass o C ≤ δ
  · have hu := iid_unit J (flat_unit ι)
    have h₁ (s : J → ι) : |mass o C - mass (o ∘ s) C| ≤ mass o C + mass (o ∘ s) C := by
      rw [abs_le];constructor <;> linarith [mass_nn o C,mass_nn (o ∘ s) C]
    refine (hu.mono h₁).trans ?_
    rw [avg_add,hu.const,unbiased,mark_true h]
    linarith [mul_nonneg hd.le (mass_nn o C)]
  rw [mark_false h,mul_zero,mul_zero,add_zero]
  exact large J hd hk (le_of_not_ge h)

def short [Fintype V] (o : ι → V) (δ : ℝ) :=
  ∑ C, mass o C * mark (mass o C ≤ δ)

lemma sample_error [Fintype V] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (hd : 0 < δ) (hk : (Fintype.card J:ℝ)⁻¹ ≤ δ^3) (o : ι → V) :
    avg (iid J (flat ι)) (fun s => gap (rank (mass o)) (rank (mass (o ∘ s)))) ≤
      δ + 2 * short o δ := by
  refine ((iid_unit J (flat_unit ι)).mono
    (fun s => contraction (cell_mass o) (cell_mass (o ∘ s)))).trans ?_
  simp only [gap,tsum_fintype]
  rw [avg_sum _ _ (fun C s => |mass o C - mass (o ∘ s) C|)]
  refine (sum_le_sum (s:=univ) (fun C _ => absolute J hd hk o C)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mass_sum_one,mul_one]
  rfl

end Bulk.PD
