module

public import Bulk.SailSpan

/-! # Invariance of the full selection when starts are permuted -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Sail
open Finset Wire Classical
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k r s t : ℕ}
    {π τ σ : Perm ι} {i l j : ι} {S U V W D : Finset ι} {a b x y z p α : ℝ}

def Fixed (σ : Perm ι) (S : Finset ι) := ∀ i, i ∉ S → σ i = i

lemma Fixed.take (h : Fixed σ S) (hi : i ∈ S) : σ i ∈ S := by
  by_contra hh
  have he := σ.injective (h (σ i) hh)
  exact hh (he.symm ▸ hi)

lemma Fixed.inverse (h : Fixed σ S) : Fixed σ⁻¹ S := by
  intro i hi
  apply σ.injective
  simp [h _ hi]

lemma moved (h : Fixed σ (starts π k U)) (hi : Start π k U i) (hr : 0 < r) (hk : r ≤ k) :
    path (π*σ) i r = path π (σ i) r := by
  have hj := mem_starts.mp (h.take (mem_starts.mpr hi))
  induction r with
  | zero => omega
  | succ r ih =>
    rw [step,step,Perm.mul_apply]
    by_cases he : r = 0
    · simp [he]
    rw [ih (by omega) (by omega),h _ (fun hx => hj.2 r (by omega) (by omega) (mem_starts.mp hx).1)]

lemma outside (h : Fixed σ (starts π k U)) (hi : i ∉ starts π k U)
    (hi' : Start τ k U i) (ht : τ = π ∨ τ = π*σ) (hk : r ≤ k) :
    path (π*σ) i r = path π i r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hh := ih (by omega)
    rw [step,step,Perm.mul_apply,hh]
    congr 1
    refine h _ fun ha => ?_
    by_cases he : r = 0
    · simp [he,hi] at ha
    have hx : path τ i r = path π i r := by rcases ht with rfl|rfl;exact rfl;exact hh
    exact hi'.2 r (by omega) (by omega) (hx.symm ▸ (mem_starts.mp ha).1)

lemma unchanged (h : Fixed σ (starts π k U)) : starts (π*σ) k U = starts π k U := by
  ext i
  rw [mem_starts,mem_starts]
  constructor
  · intro hi
    by_contra hn
    refine hn ⟨hi.1,fun r hr hk => ?_⟩
    rw [← outside h (mt mem_starts.mp hn) hi (Or.inr rfl) hk]
    exact hi.2 _ hr hk
  intro hi
  refine ⟨hi.1,fun r hr hk => ?_⟩
  rw [moved h hi hr hk]
  exact (mem_starts.mp (h.take (mem_starts.mpr hi))).2 _ hr hk

lemma ends (h : Fixed σ (starts π k U)) (hk : 0 < k) :
    (starts (π*σ) k U).image (fun i => path (π*σ) i k) =
      (starts π k U).image (fun i => path π i k) := by
  rw [unchanged h]
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨σ i,h.take hi,(moved h (mem_starts.mp hi) hk le_rfl).symm⟩
  intro hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨σ⁻¹ i,h.inverse.take hi,by
    rw [moved h (mem_starts.mp (h.inverse.take hi)) hk le_rfl];simp⟩

end Bulk.Sail
