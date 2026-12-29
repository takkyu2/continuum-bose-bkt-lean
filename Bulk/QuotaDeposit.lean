module

public import Bulk.Quota
public import Bulk.RotorCosets

/-! # Finite tests vanishing at the origin for an arbitrary additive code -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Classical RelayShift Batch
open scoped ENNReal

variable {z : Space} {u v j t s : ℕ} {f : ℝ → ℝ} {G : Type} {ω : G → ℝ}
    {a b : G → ℝ≥0∞} {U V : ℝ≥0∞}
variable {n : ℕ}

lemma blank_first (hz : z 0 ≠ 0) (hn : 1 ≤ n) (x : ℝ) :
    1 ≤ fan z n blank x := by
  have h (t : ℝ) : 1 ≤ flipAvg (z 0) blank t := by
    simp only [flipAvg,blank]
    by_cases ht : t = 0
    · simp [ht,hz]
    rw [ite_eq_right ht]
    split <;> norm_num
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,fan_add]
  exact fan_floor (flip_floor (flip_floor h (z 1)) (z 2)) z k x


def deposit (z : Space) (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  if x ∈ Set.range (code z) then blank x else approx n (f (x-c))

lemma deposit_test (hz : z 0 ≠ 0) (hu : 1 ≤ u) (hf : Cost z u f) (c : ℝ) (n : ℕ) :
    Short z u (deposit z c f n) := by
  obtain ⟨H,hH,h⟩ := hf.cap
  have hm : Measurable blank :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hd : Measurable (approx n) :=
    (measurable_of_countable (readout n)).comp (measurable_digits n)
  have h0 : 0 ∈ Set.range (code z) := ⟨0,code_zero z⟩
  refine ⟨⟨Measurable.ite (Set.countable_range _).measurableSet hm
    (hd.comp (hf.meas.comp (measurable_id.sub_const _))),?_,?_,?_⟩,by simp [deposit,h0,blank],?_⟩
  · intro x
    rw [deposit]
    split
    · unfold blank;split <;>norm_num
    exact (hf.nn _).trans (approx_lo n _)
  · refine ⟨H+2,by positivity,fun x => ?_⟩
    rw [deposit]
    split
    · unfold blank;split <;>linarith
    refine (approx_hi n (hf.nn _)).trans (add_le_add (h _) ?_)
    have h1 : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith
  · intro x
    by_cases hx : x ∈ Set.range (code z)
    · refine (blank_first hz hu x).trans (fan_at ?_ _)
      intro w
      have he : x+code z w ∈ Set.range (code z) := by
        obtain ⟨v,rfl⟩ := hx
        exact ⟨v+w,code_add z v w⟩
      rw [deposit,if_pos he]
    refine (hf.floor (x-c)).trans (fan_at ?_ _)
    intro w
    have he : x+code z w ∉ Set.range (code z) := by
      rintro ⟨v,hv⟩
      exact hx ⟨v-w,by rw [code_sub,hv,add_sub_cancel_right]⟩
    rw [deposit,if_neg he,show x-c+code z w=x+code z w-c by ring]
    exact approx_lo _ _
  · refine (((approx_finite n H).insert 0).insert 2).subset ?_
    rintro _ ⟨x,rfl⟩
    rw [deposit]
    split
    · unfold blank;split <;>simp
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨_,h _,rfl⟩)

end Bulk.Roll
