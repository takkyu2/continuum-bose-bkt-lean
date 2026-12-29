module

public import Bulk.BayCells
public import Bulk.ChoiceTorus

/-! # Incident energy and its periodized lower bound -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}

def link (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (i l : Fin n) :=
  if i = l then (0:ℝ) else (min (pairValue v L (P i - P l)) m).toReal

def field (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (i : Fin n) :=
  ∑ l, link v L m P i l

lemma link_nonneg (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (i l : Fin n) :
    0 ≤ link v L m P i l := by unfold link; split <;> simp

lemma link_symm (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (i l : Fin n) :
    link v L m P i l = link v L m P l i := by
  rw [link,link,← neg_sub (P l) (P i),pairValue_neg]
  split <;> rename_i he <;> simp [eq_comm (a:=l),he]

lemma field_nonneg (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (i : Fin n) :
    0 ≤ field v L m P i := sum_nonneg fun _ _ => link_nonneg _ _ _ _ _ _

lemma field_meas (hv : IsRepulsive v) (L : ℝ) (m : ℕ) (i : Fin n) :
    Measurable (fun P => field v L m P i) := by
  unfold field
  refine Finset.measurable_sum _ fun l _ => ?_
  unfold link
  split <;> have := hv.measurable <;> fun_prop

lemma field_rel (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space n) (σ : Perm (Fin n))
    (i : Fin n) : field v L m (P ∘ σ) i = field v L m P (σ i) := by
  rw [field,field,← Equiv.sum_comp σ (link v L m P (σ i))]
  simp [link]

lemma energy_split (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (P : Vec Space (n+1)) :
    energy v L m P = field v L m P 0 + energy v L m (drop P) := by
  change 2⁻¹ * ∑ i, (∑ l, link v L m P i l) = _
  have he : (∑ i : Fin n, link v L m P i.succ 0) = field v L m P 0 := by
    rw [field,Fin.sum_univ_succ,show link v L m P 0 0 = 0 by simp [link],zero_add]
    exact sum_congr rfl fun i _ => link_symm _ _ _ _ _ _
  have hr (i : Fin n) : (∑ l, link v L m P i.succ l) =
      link v L m P i.succ 0 + field v L m (drop P) i := by
    rw [Fin.sum_univ_succ];simp [field,link,drop]
  rw [Fin.sum_univ_succ]
  simp_rw [hr]
  rw [sum_add_distrib,he]
  change 2⁻¹ * (field v L m P 0 + (field v L m P 0 + _)) =
    field v L m P 0 + 2⁻¹ * ∑ i, field v L m (drop P) i
  ring

end Bulk.Bay
