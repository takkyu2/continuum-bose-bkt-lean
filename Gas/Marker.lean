module

public import BoseGas2D.Model

/-! # Marking actual Bose permutations -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas

namespace Tag

open Equiv

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem (π : Perm ι) (i j : ι) : j ∈ orbit π i ↔ π.SameCycle i j := by
  simp [orbit]

theorem size (π : Perm ι) (i : ι) :
    1 ≤ (orbit π i).card ∧ (orbit π i).card ≤ Fintype.card ι :=
  ⟨Finset.card_pos.mpr ⟨i,(mem π i i).mpr .rfl⟩,Finset.card_le_univ _⟩

theorem map_pow {π : Perm ι} {σ : Perm κ} {e : ι → κ} (h : ∀ i, σ (e i) = e (π i))
    (i : ι) (k : ℕ) : (σ^k) (e i) = e ((π^k) i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,h]

theorem mapped {π : Perm ι} {σ : Perm κ} (e : ι ↪ κ) (h : ∀ i, σ (e i) = e (π i)) (i : ι) :
    orbit σ (e i) = (orbit π i).map e := by
  ext j
  rw [mem,Finset.mem_map]
  constructor
  · intro hj
    obtain ⟨k,hk⟩ := hj.exists_nat_pow_eq
    refine ⟨(π^k) i,(mem _ _ _).mpr (by rw [Perm.sameCycle_pow_right]),?_⟩
    exact (map_pow h i k).symm.trans hk
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨l,rfl⟩ := ((mem _ _ _).mp hk).exists_nat_pow_eq
    rw [← map_pow h,Perm.sameCycle_pow_right]


theorem relabel (e : ι ≃ κ) (i : ι) (π : Perm ι) :
    orbit (e.permCongr π) (e i) = (orbit π i).map e.toEmbedding :=
  mapped e.toEmbedding (by intro a; simp [Equiv.permCongr_apply]) _

theorem rotate {k : ℕ} [NeZero k] (a : Fin k) : orbit (finRotate k) a = Finset.univ := by
  refine Finset.eq_univ_of_forall fun i => (mem _ _ _).mpr ?_
  have he : ((finRotate k)^(i-a).val) a = i := by
    rw [Perm.coe_pow,← finCycle_eq_finRotate_iterate]
    simp [finCycle]
  rw [← he,Perm.sameCycle_pow_right]


theorem block {k : ℕ} [NeZero k] (σ : Perm κ) (a : Fin k) :
    orbit (Equiv.sumCongr (finRotate k) σ) (Sum.inl a) =
      Finset.univ.map (Function.Embedding.inl : Fin k ↪ Fin k ⊕ κ) := by
  rw [← rotate a]
  exact mapped (π := finRotate k) (σ := Equiv.sumCongr (finRotate k) σ)
    Function.Embedding.inl (fun _ => rfl) a

theorem card_block {k : ℕ} [NeZero k] (σ : Perm κ) (a : Fin k) :
    (orbit (Equiv.sumCongr (finRotate k) σ) (Sum.inl a)).card = k := by
  rw [block,Finset.card_map,Finset.card_univ,Fintype.card_fin]

end Tag
end BoseGas2D.Gas
