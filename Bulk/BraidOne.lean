module

public import Bulk.BraidFine

/-! # One and two selected entries of the physical matching -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Route.Table
open Bulk.Wire Bulk.Prune Bulk.Block Classical MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m j M : ℕ}
  {D : Table ι} {g : D.Gas} {π : Perm ι} {r ε p η K B : ℝ} {d : Way} {i k : ι} {S U : Finset ι}


lemma Fine.lower_one (h : Fine g r η) (hb : D.back π ≠ 0) (hi : D.Eligible i (π i) d) :
    g.part π .univ * ((1-η)*r) ≤
      avg (g.rateLaw r π) (fun c => Braid.fee (D.paid η) d (π,c) i) := by
  have he := h.mean π d {i}
  simp only [Finset.prod_singleton,allot,ite_eq_left hi,Finset.sdiff_singleton_eq_erase] at he
  rw [he,paid]
  have h1 := (h.single hb hi (Finset.mem_univ i)).2
  linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.mpr h.le) h.pos.le)]

lemma Fine.lower_sum (h : Fine g r η) (hb : D.back π ≠ 0)
    (hs : ∀ i ∈ S, D.Eligible i (π i) d) :
    g.part π .univ * ((1-η)*r) * S.card ≤
      avg (g.rateLaw r π) (fun c => Braid.income (D.paid η) d (π,c)) := by
  have he := Finset.sum_le_sum fun i hi => h.lower_one hb (hs i hi)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at he
  unfold Braid.income
  rw [avg_sum _ _ (fun i c => Braid.fee (D.paid η) d (π,c) i)]
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun i _ _ => Finset.sum_nonneg fun c _ => mul_nonneg (h.law_nn hb c)
      (h.pay.fee_nn _ _ _))

lemma Fine.overlap (h : Fine g r η) (hb : D.back π ≠ 0) (hi : D.Eligible i (π i) d)
    (hk : D.Eligible k (π k) d) (hn : i ≠ k) :
    g.part π (.univ \ {i,k}) * (D.paid η i (π i) * D.paid η k (π k)) ≤ g.part π .univ := by
  have he : Finset.univ \ {i,k} = (Finset.univ.erase i).erase k := by ext; simp; tauto
  have h1 := (h.single hb hi (Finset.mem_univ i)).1
  have h2 := (h.single hb hk (Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩ :
    k ∈ Finset.univ.erase i)).1
  rw [he,mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 (h.pay.nn _ _)).trans h1

lemma Fine.upper_pair (h : Fine g r η) (hb : D.back π ≠ 0) (hn : i ≠ k) (d : Way) :
    avg (g.rateLaw r π) (fun c => Braid.fee (D.paid η) d (π,c) i *
      Braid.fee (D.paid η) d (π,c) k) ≤ g.part π .univ * r^2 := by
  have he := h.mean π d {i,k}
  simp only [Finset.prod_insert (show i ∉ ({k} : Finset ι) by simp [hn]),Finset.prod_singleton] at he
  rw [he,allot,allot]
  have hx := mul_nonneg ((g.lawAt π).nn .univ g.S) (sq_nonneg r)
  by_cases hi : D.Eligible i (π i) d
  · by_cases hk : D.Eligible k (π k) d
    · rw [ite_eq_left hi,ite_eq_left hk]
      linarith only [mul_le_mul_of_nonneg_right (h.overlap hb hi hk hn) (sq_nonneg r)]
    · rw [ite_eq_right hk,zero_mul,mul_zero,mul_zero];exact hx
  · rw [ite_eq_right hi,zero_mul,zero_mul,mul_zero];exact hx

end Bulk.Route.Table
