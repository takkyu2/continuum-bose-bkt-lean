module

public import Bulk.MosaicDiagonal

/-! # Comparing an arbitrary family of paid tags with the designated wires -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Net.Mosaic
open Bulk.Block Bulk.Wire Classical

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] {b m j k : ℕ}
    {G : Network ι V b m} {P R T : Finset ι} {x y z : Point} {a p q ε η : ℝ}

lemma sites_le (G : Network ι V b m) (j : ℕ) (x : Point) :
    ((sites G j x).card:ℝ) ≤ vol b j := by
  rw [← cast_size b j x]
  exact Nat.cast_le.mpr (Finset.card_le_card (leaves_in _ _ _ _))

def share (G : Network ι V b m) (j : ℕ) (x : Point) (π : Perm ι) (u : ι → ℝ) :=
  ∑ i, u i * shareOf (mass G j x) (cap b m j) π i

lemma integrate_rows (hb : 0 < b) (G : Network ι V b m) (j : ℕ) (x : Point)
    (u : Perm ι → ι → ℝ) (a : ℝ) :
    2*a * cap b m j * avg G.weight (fun π => share G j x π (u π)) ≤
      vol b j * (avg G.weight (fun π => gram π (u π) (u π)) +
        a^2 * (32*(m:ℝ) * ((32*m+1)/2))) := by
  have h (z) (hz : z ∈ sites G j x) :
      2*a * avg G.weight (fun π => gram π (u π) (row G z)) ≤
        avg G.weight (fun π => gram π (u π) (u π)) + a^2 * (32*(m:ℝ) * ((32*m+1)/2)) := by
    have ht := G.unit.mono fun π => tangent π (u π) (row G z) a
    rwa [avg_left,avg_add,avg_left,row_half (site_primary hz)] at ht
  have hs := Finset.sum_le_sum h
  rw [← Finset.mul_sum,← avg_sum _ _ (fun z π => gram π (u π) (row G z)),
    Finset.sum_const,nsmul_eq_mul] at hs
  simp only [cross_sum hb,avg_left] at hs
  rw [mul_assoc (2*a)]
  exact hs.trans (mul_le_mul_of_nonneg_right (sites_le G j x)
    (add_nonneg (G.unit.nonneg fun π => square π (u π)) (by positivity)))

def charge (m : ℕ) := 1 / (2 * (32*(m:ℝ)))

lemma insert_rows (hb : 0 < b) (G : Network ι V b m) (j : ℕ) (x : Point)
    (u : Perm ι → ι → ℝ) (B : ℝ) :
    2*B * avg G.weight (fun π => share G j x π (u π)) ≤
      avg G.weight (fun π => gram π (u π) (u π)) + B^2 * (1/2 + charge m) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr G.pos
  have h := integrate_rows hb G j x u (B/(32*m))
  rw [cap,show 2 * (B / (32*(m:ℝ))) * (32*m * vol b j) = vol b j * (2*B) by
    field_simp,
    mul_assoc,show (B/(32*(m:ℝ)))^2 * (32*m*((32*m+1)/2)) = B^2 * (1/2+charge m) by
    unfold charge; field_simp] at h
  exact (mul_le_mul_iff_right₀ (size_pos hb j)).mp h

end Bulk.Net.Mosaic
