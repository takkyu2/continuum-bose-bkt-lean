module

public import Bulk.RotorCube
public import Bulk.RotorOrbit
public import Bulk.BatchSingle

/-! # A lower payment per batch after arbitrary admissible erasures -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Set Classical RelayShift Batch Bulk.Cubic
open scoped ENNReal

variable {m n k N K M B l : ℕ} {L r s ν lam p b : ℝ}
  {u : Rows n} {v : Fin k → Fin n} {h : Rows k}
  {a : Fin n → Fin 3 → ℤ} {F : Finset (Vertex N)} {J : Edge N → Finset (Fin k)}
  [NeZero N] {z : Space}

def floorMass (M l : ℕ) (p b : ℝ) (z : Space) (F : Finset (Vertex N)) :=
  worstMean p F (fee M l b z)

lemma floor_nn (hp : 0 ≤ p) (hb : 0 ≤ b) (M l : ℕ) (z : Space) (F : Finset (Vertex N)) :
    0 ≤ floorMass M l p b z F := by
  refine le_csInf (FlagMix.nonempty_means hp F _) ?_
  rintro _ ⟨μ,_,rfl⟩
  exact integral_nonneg (fee_pos hb _ _ _)

lemma floor_cap (hp : 0 ≤ p) (hb : 0 ≤ b) (hb1 : b ≤ 1) (M l : ℕ) (z : Space)
    (F : Finset (Vertex N)) : floorMass M l p b z F ≤ 1 := by
  refine le_trans (PieceBounds.worstMean_le (fee_pos hb M l z) (FlagMix.isFlagLaw_dirac hp F)) ?_
  rw [integral_dirac,fee]
  split
  · exact pow_le_one₀ hb hb1
  exact zero_le_one

lemma short_blank (hz : Function.Injective (code z)) (hl : 1 ≤ l) : Short z l blank := by
  refine ⟨⟨Measurable.ite (measurableSet_singleton _) measurable_const measurable_const,
    fun t => ?_,⟨2,by norm_num,fun t => ?_⟩,blank_fan hz hl⟩,by simp [blank],?_⟩
  · unfold blank;split <;>norm_num
  · unfold blank;split <;>norm_num
  refine (show ({0,2}:Set ℝ).Finite by simp).subset ?_
  rintro _ ⟨x,rfl⟩
  unfold blank;split <;>simp

lemma floor_univ (hp : 0 ≤ p) (hb : 0 ≤ b) (hz : Function.Injective (code z)) (hl : 1 ≤ l)
    (N : ℕ) [NeZero N] (M : ℕ) :
    floorMass M l p b z (Finset.univ : Finset (Vertex N)) = 0 :=
  le_antisymm (PieceBounds.worstMean_univ_le p (fee_pos hb _ _ _)
    (probe M hb (short_blank hz hl)).erased) (floor_nn hp hb _ _ _ _)

lemma probe_score {f : ℝ → ℝ} (hb : 0 ≤ b) (hf : Short z l f)
    (M : ℕ) (s L : ℝ) (a : Fin k → Fin 3 → ℤ) :
    (probe M hb hf).score N s L a = line z L := by
  funext y
  simp only [Test.score,Test.route,Test.coord,probe,line,Finset.sum_const_zero,add_zero]

end Bulk.Roll
