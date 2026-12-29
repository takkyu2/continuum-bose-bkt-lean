module

public import Bulk.AvenuePhysical

/-! # An integral duration comparable with the inverse density -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Junction
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}
open Avenue
variable {θ ζ y J W₀ : ℝ}


lemma length (hd : 0 < d) (hδ : 0 < δ) (ht : (2/δ)*d ≤ T) :
    ∃ k : ℕ, δ/2 ≤ ((k+1:ℕ):ℝ)*(1/T)*d ∧ ((k+1:ℕ):ℝ)*(1/T)*d ≤ δ := by
  have ht' := lt_of_lt_of_le (by positivity : 0 < 2/δ*d) ht
  let x := δ*T/(2*d)
  have hx : 1 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at ht
    linarith
  have hl := Nat.le_ceil x
  have hu := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have hm : 0 < ⌈x⌉₊ := by exact_mod_cast (show (0:ℝ) < ⌈x⌉₊ by linarith)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh : x*(1/T)*d = δ/2 := by unfold x;field_simp
  refine ⟨k,?_⟩
  rw [← Nat.succ_eq_add_one,← hk]
  constructor
  · rw [← hh];gcongr
  calc
    _ ≤ (x+x)*(1/T)*d := by gcongr;linarith
    _ = δ := by linarith

def reach (A δ : ℝ) := 45*A/√(δ/2)

lemma span (hd : 0 < d) (ha : 0 < A) (hδ : 0 < δ) (ht : 0 < t) (hl : δ/2 ≤ t*d) :
    45*(A/√d) ≤ reach A δ * √t := by
  have he := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_mul ht.le] at he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),reach,mul_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  gcongr

lemma ceiling (ht : 0 < t) (hd : 0 < d) (h : t*d ≤ 1) : √t ≤ 1/√d := by
  rw [le_div_iff₀ (by positivity),← Real.sqrt_mul ht.le]
  simpa using Real.sqrt_le_sqrt h

end Bulk.Junction
