module

public import Bulk.ArcBound

/-! # The two directed subintervals occupy only a triangle of the product sum -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open MeasureTheory Filter Topology Fugacity
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {k j m n i B : ℕ} {L T h I D x y ε η q z : ℝ}
open Finset


lemma triangle (B : ℕ) (G : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ G i j) :
    (∑ i ∈ range B, ∑ j ∈ range i, G j (i-(j+1))) ≤
      ∑ j ∈ range B, ∑ k ∈ range B, G j k := by
  let S := (range B).sigma fun i => range i
  let e (p : (i : ℕ) × ℕ) := (p.2,p.1-(p.2+1))
  have hsub : S.image e ⊆ range B ×ˢ range B := by
    intro x hx
    obtain ⟨⟨i,j⟩,hy,rfl⟩ := mem_image.mp hx
    simp only [S,mem_sigma,mem_range] at hy
    simp only [e,mem_product,mem_range]
    omega
  have hinj : Set.InjOn e S := by
    rintro ⟨i,j⟩ h ⟨a,b⟩ h' he
    simp only [S,mem_coe,mem_sigma,mem_range] at h h'
    simp only [e,Prod.mk.injEq] at he
    obtain ⟨rfl,he⟩ := he
    rw [show i = a by omega]
  have hsl := sum_le_sum_of_subset_of_nonneg (f:=fun x => G x.1 x.2) hsub
    (fun i _ _ => hg _ _)
  rw [sum_image hinj,sum_product] at hsl
  unfold S at hsl
  rw [sum_sigma] at hsl
  exact hsl

def m₀ (f : ℕ → ℝ) (B : ℕ) := ∑ i ∈ range B, f (i+1)

def m₁ (f : ℕ → ℝ) (B : ℕ) := ∑ i ∈ range B, (i+1:ℕ) * f (i+1)

lemma convolution (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (B : ℕ) :
    (∑ i ∈ range B, ∑ j ∈ range i,
      ((i+1:ℕ):ℝ) / 2 * (f (j+1) * f (i-j))) ≤ m₁ f B * m₀ f B := by
  let G (j k : ℕ) := (((j+1:ℕ):ℝ)+((k+1:ℕ):ℝ))/2*(f (j+1)*f (k+1))
  refine le_trans ?_ ((triangle B G fun i j => mul_nonneg (by positivity)
    (mul_nonneg (hf _) (hf _))).trans_eq ?_)
  · refine sum_le_sum fun i _ => sum_le_sum fun j hj => le_of_eq ?_
    have := mem_range.mp hj
    unfold G
    rw [show i-(j+1)+1 = i-j by omega,← Nat.cast_add,show j+1+(i-j) = i+1 by omega]
  unfold m₀ m₁
  have h (j k : ℕ) : G j k =
      (j+1:ℕ)*f (j+1)/2*f (k+1) + f (j+1)*(((k+1:ℕ):ℝ)*f (k+1)/2) := by
    unfold G
    ring
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div]
  ring

end Bulk.Bath
