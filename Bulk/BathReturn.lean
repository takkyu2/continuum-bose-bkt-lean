module

public import Bulk.FugacityReturn
public import Bulk.BathTerm
public import Bulk.FugacityLaw

/-! # A return-dependent bound for the actual tagged cycle in continuous time -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bath
open Bulk.Fugacity

open MeasureTheory Finset Filter Topology Tag LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T D : ℝ} {n m j k i : ℕ}

open Limit
open BoseGas2D.Gas (orbit)

lemma returns (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hn : ((n+1:ℕ):ℝ) ≤ D * L^3) (hi : i ≤ n) :
    lower (atHeat L) D (strength v) (i+1) * (partZ v L (n-i) / partZ v L (n+1)) ≤
        ((n+1:ℕ):ℝ) / L^3 * len v L 1 n (i+1) ∧
    ((n+1:ℕ):ℝ) / L^3 * len v L 1 n (i+1) ≤
        torus L (i+1) * (partZ v L (n-i) / partZ v L (n+1)) := by
  let F := fun π : Perm (Fin (n+1)) => if (orbit π 0).card = i+1 then (1:ℝ) else 0
  let G := fun _ : Perm (Fin (n-i)) => (1:ℝ)
  have hF : ∀ π, 0 ≤ F π := fun π => by unfold F; split <;> norm_num
  have hG : ∀ π, 0 ≤ G π := fun _ => zero_le_one
  have hl := one_pos.trans_le hL
  have h := fun m j => Bath.term hv hl m j (Nat.succ_pos i)
    ((Nat.cast_le.mpr (by omega : n-i ≤ n+1)).trans hn)
  have h' := fun m j => sandwich hv hL hD m j (n-i) (Nat.succ_pos i)
    ((Nat.cast_le.mpr (by omega : n-i ≤ n+1)).trans hn)
  have e (m j : ℕ) : Tag.z v L 1 m j G = torusPart v L 1 m j (n-i) := by
    rw [show G = fun _ => 1 from rfl,z_const hv.measurable one_pos, ENNReal.ofReal_one,one_mul]
  have e' : mass L (planeKernel v L (1/1)) G = partZ v L (n-i) := by
    rw [partZ,partitionFunction_zero hv.measurable hl one_pos,Complex.ofReal_re]
    exact mass_one _
  have hp := lower_pos (atHeat L) D (strength v) (Nat.succ_pos i)
  have ht : 0 ≤ torus L (i+1) := ENNReal.toReal_nonneg
  have hz := partZ_pos hv hl (n+1)
  change _ ≤ _ * boseMean _ _ _ _ (fun π _ => F π) ∧
    _ * boseMean _ _ _ _ (fun π _ => F π) ≤ _
  rw [mean_eq]
  change _ ≤ _ * (_ / partZ v L (n+1)) ∧ _ * (_ / partZ v L (n+1)) ≤ _
  constructor
  · have hh := law_transfer hv hl one_pos hG hF (a:=L^3*lower (atHeat L) D (strength v) (i+1))
      (b:=((n+1:ℕ):ℝ)) (by positivity) (by positivity) (fun m j => by
        unfold F
        rw [e, ENNReal.ofReal_natCast,extract hv L one_pos m j hi]
        exact h m j)
    rw [e'] at hh
    field_simp
    linarith
  · have hh := law_transfer hv hl one_pos hF hG (a:=((n+1:ℕ):ℝ)) (b:=L^3*torus L (i+1))
      (by positivity) (by positivity) (fun m j => by
        unfold F
        rw [e, ENNReal.ofReal_natCast,extract hv L one_pos m j hi]
        exact (h' m j).2)
    rw [e'] at hh
    field_simp
    linarith

end Bulk.Bath
