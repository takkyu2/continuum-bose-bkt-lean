module

public import Bulk.ShoreDrain

/-! # Exact factorials in the local counting argument -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset BoseGas2D.Gas
open BoseGas2D.Gas.Tag (sector relabel card_block)
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {f : S → ℝ} {a b t : ℝ} {B n i k : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def tail (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
    (B : ℕ) (f : S → ℝ) (n : ℕ) (a : ℝ) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), mass ν M E B f a π

def base (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (n : ℕ) :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Perm (Fin n), sector ν M E π

lemma tail_le : tail ν M E B f n a ≤ base ν M E n := by
  refine mul_le_mul_right (sum_le_sum fun π _ => lintegral_mono (fun w => ?_)) _
  unfold gate
  split <;> simp [dens]

lemma sorted (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y) (n : ℕ) :
    ENNReal.ofReal a * tail ν M E B f (n+1) a ≤
      ∑ i ∈ range (n+1), ((n-i)! : ℝ≥0∞)⁻¹ * ∑ σ : Perm (Fin (n-i)),
        mark ν M E B f a (Sum.inl 0) (sumCongr (finRotate (i+1)) σ) := by
  let F := fun (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι) (π : Perm ι) =>
    mark ν M E B f a x π
  have hu (x : Fin (n+1)) : ∑ π, F _ x π = ∑ π, F (Fin (n+1)) 0 π := by
    rw [← Equiv.sum_comp (Equiv.swap 0 x).permCongr]
    exact sum_congr rfl fun π _ => by simpa [F] using
      (mark_map (ν:=ν) (M:=M) (E:=E) (B:=B) (f:=f) (a:=a) (Equiv.swap 0 x) π 0)
  have ha := BoseGas2D.Gas.Tag.sort F (fun _ _ _ _ _ _ e x π => mark_map e π x) n
  refine le_trans ?_ ha.le
  rw [tail,mul_left_comm, Finset.mul_sum]
  refine (mul_le_mul_right (sum_le_sum (g:=fun π => ∑ x, F _ x π)
    (fun π _ => mark_cap hM hE hf hf₀ π)) _).trans_eq ?_
  rw [sum_comm]
  simp_rw [hu]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]

end Bulk.Shore
