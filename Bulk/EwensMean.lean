module

public import Bulk.EwensTest
public import Bulk.PearlPhysical

/-! # Compensation in expectation and complementary tests of the sample partition -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Ewens
open Wire Classical Finset Function
open BoseGas2D.Gas (orbit)

variable {J ι V : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] {n k : ℕ} {a b : J} {s : J → ι} {p q : ι → ℝ}
    {w w' : J → ι → ℝ} {u : ι → V} {π : Perm ι} {θ β δ ε r c M : ℝ}

open scoped ENNReal
variable {v : Space → ℝ≥0∞} {L T : ℝ}

def physical (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (F : RelationTest J) :=
  boseMean v L T (n+1) (fun π _ => expectation (flat (Fin (n+1))) F π)

lemma mean_total (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    boseMean v L T (n+1) (fun π _ => total π) =
      ((n+1:ℕ):ℝ) * Pearl.mean v L T n (fun t => t) := by
  simp_rw [total_eq]
  exact Half.mean_full hv hL hT n (f:=fun t => t) ⟨rfl,fun _ h _ => ⟨sub_nonneg.mpr h,le_rfl⟩⟩

lemma mean_target (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    (F : RelationTest J) (c M : ℝ) :
    boseMean v L T (n+1) (fun π _ => M⁻¹ * target c F π) =
      M⁻¹ * (((n+1:ℕ):ℝ) * physical v L T n F +
        weight J / c * (((n+1:ℕ):ℝ) * Pearl.mean v L T n (fun t => t))) := by
  simp only [target,Fintype.card_fin,Tag.scale,Tag.add,mean_total hv hL hT,physical]

def other (F : RelationTest J) : RelationTest J := fun R => 1 - F R

omit [Fintype J] [DecidableEq J] in
lemma other_bound {F : RelationTest J} (hf : Bounded F) : Bounded (other F) := by
  intro R
  exact ⟨sub_nonneg.mpr (hf R).2,sub_le_self _ (hf R).1⟩

lemma ref_other (F : RelationTest J) : reference (other F) = 1 - reference F := by
  unfold reference other
  rw [avg_sub,(flat_unit _).const]

lemma physical_other (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ)
    (F : RelationTest J) : physical v L T n (other F) = 1 - physical v L T n F := by
  have he (π : Perm (Fin (n+1))) :
      expectation (flat _) (other F) π + expectation (flat _) F π = 1 := by
    unfold expectation observe other
    rw [← avg_add]
    simp only [sub_add_cancel,(iid_unit J (flat_unit (Fin (n+1)))).const]
  rw [eq_sub_iff_add_eq,physical,physical,← Tag.add]
  simp_rw [he]
  exact Tag.mean_const hv hL hT _ _

lemma drop_cost {a b N x y η : ℝ} (hN : 0 < N) (hm : 0 < M) (hx : 1/2-η ≤ x)
    (hβ : 0 ≤ β)
    (ht : M⁻¹ * (N*y + β*(N*x)) ≤ M⁻¹ * (N*(a+b+β/2)) + η*N/2) :
    y ≤ a+b+(β+M/2)*η := by
  have hh := mul_le_mul_of_nonneg_left ht hm.le
  rw [mul_add M (M⁻¹ * _) _,mul_inv_cancel_left₀ hm.ne',mul_inv_cancel_left₀ hm.ne'] at hh
  apply le_of_mul_le_mul_left _ hN
  linarith only [hh,mul_le_mul_of_nonneg_left hx (mul_nonneg hβ hN.le)]

end Bulk.Ewens
