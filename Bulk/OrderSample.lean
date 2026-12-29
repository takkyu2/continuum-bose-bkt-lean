module

public import Bulk.OrderMass

/-! # Size bias of a block frequency via one replacement in the sample -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.PD
open Wire Classical Finset Function Filter
open BoseGas2D.Gas (orbit)
open scoped Topology ENNReal

variable {J ι V : Type} {n k m j r : ℕ} {a b c t ε δ x y L T d A : ℝ}
    {v : Space → ℝ≥0∞} {F : (ℕ → ℝ) → ℝ}

open Ewens (iid flat flat_unit iid_unit fresh_one interchange)

variable [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι] [Nonempty ι]
    {o : ι → V} {C : V}

omit [Fintype ι] [Nonempty J] [Nonempty ι] in
lemma one_draw (o : ι → V) (C : V) (s : J → ι) (a : J) (i : ι) :
    mass (o ∘ update s a i) C ≤ mass (o ∘ s) C + (Fintype.card J:ℝ)⁻¹ := by
  have h (b : J) : mark ((o ∘ update s a i) b = C) ≤
      mark ((o ∘ s) b = C) + mark (a = b) := by
    by_cases he : b = a
    · subst b
      rw [mark_true rfl]
      exact (mark_le _).trans (le_add_of_nonneg_left (mark_nn _))
    rw [comp_apply,update_of_ne he,comp_apply,mark_false (Ne.symm he),add_zero]
  have hh := sum_le_sum (s:=univ) fun b _ =>
    mul_le_mul_of_nonneg_left (h b) (by positivity : 0 ≤ (Fintype.card J:ℝ)⁻¹)
  simp only [mul_add,sum_add_distrib] at hh
  rw [← mul_sum _ (fun b => mark (a = b)),mark_sum,mul_one] at hh
  exact hh

lemma empirical (o : ι → V) (C : V) (f : (J → ι) → ℝ) :
    avg (iid J (flat ι)) (fun s => mass (o ∘ s) C * f s) =
    avg (flat J) fun a => avg (iid J (flat ι)) fun s =>
    avg (flat ι) fun i => mark (o i = C) * f (update s a i) := by
  let G (a : J) (s : J → ι) := mark (o (s a) = C) * f s
  have hr (a : J) : avg (iid J (flat ι)) (G a) =
      avg (iid J (flat ι)) fun s => avg (flat ι) fun i => mark (o i = C) * f (update s a i) := by
    rw [← fresh_one (flat_unit ι) a (G a)]
    simp only [G,update_self]
  have he (s : J → ι) : mass (o ∘ s) C * f s = avg (flat J) (fun a => G a s) := by
    unfold mass chance
    rw [← avg_right];rfl
  simp_rw [he]
  rw [interchange _ _ (fun s a => G a s)]
  exact sum_congr rfl fun a _ => congrArg (fun y => flat J a * y) (hr a)

lemma unbiased (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (o : ι → V) (C : V) :
    avg (iid J (flat ι)) (fun s => mass (o ∘ s) C) = mass o C := by
  change _ = avg (flat ι) (fun i => mark (o i = C))
  simpa only [mul_one,(iid_unit J (flat_unit ι)).const,(flat_unit J).const] using
    empirical o C (fun _ : J → ι => 1)

end Bulk.PD
