module

public import Bulk.SurviveSum
public import Bulk.TurnCells

/-! # Only the auxiliary separation test is relaxed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j : ℕ} {X : Par} {A B y : Fin n → Space} {ω : Inner (Fin n) j}
    {σ G T S₁ S₂ : Finset (Fin n)} {U : Weights n j} {q H : ℝ}


variable {r r' : ℝ}

lemma relax_test {i : Fin n} {z : Space} {P Q : Fin n → Fin (j+1) → Space}
    (hr : r ≤ r') (ht : PassesTests X.v X.L X.h X.m X.s r' P Q B G i z) :
    PassesTests X.v X.L X.h X.m X.s r P Q B G i z :=
  ⟨ht.near_start,ht.near_end,fun a ha => hr.trans_lt (ht.separated a ha),ht.first,ht.second⟩

lemma relax_leg {ν : ℝ} {i : Fin n} {P Q : Fin n → Fin (j+1) → Space}
    (hr : r ≤ r') (ht : IsStrong X.v X.L X.h X.m X.s r' ν P Q B i) :
    IsStrong X.v X.L X.h X.m X.s r ν P Q B i := by
  refine ⟨ht.confined,fun a ha => ⟨hr.trans_lt (ht.separated a ha).1,
    hr.trans_lt (ht.separated a ha).2⟩,relax_test (X := X) hr ht.passes,fun d e => ?_⟩
  exact (ht.supply d e).trans (measure_mono fun z hz => ⟨hz.1,relax_test (X := X) hr hz.2⟩)

lemma relax_flags (X : Par) (hr : X.r₀ ≤ r') (V : Finset (Vertex X.N))
    (P Q : Fin n → Fin (j+1) → Space) (B : Fin n → Space) (q₁ : ℝ) :
    flagBound X.v X.N X.s X.h X.r₀ (X.ν/2) X.α q₁ X.m X.K X.M₁ V P Q B ≤
    flagBound X.v X.N X.s X.h r' (X.ν/2) X.α q₁ X.m X.K X.M₁ V P Q B := by
  unfold flagBound
  refine Finset.sum_le_sum fun σ _ => mul_le_mul_right (Finset.sum_le_sum fun U _ => ?_) _
  split
  next h =>
    refine le_of_eq (ite_eq_left ?_).symm
    intro x hx
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (h x hx)
    intro i hi
    obtain ⟨ha,hb,hc,hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨ha,hb,relax_leg (X := X) hr hc,hd⟩
  exact zero_le

end Bulk.Turn
