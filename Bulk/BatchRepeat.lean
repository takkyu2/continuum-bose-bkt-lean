module

public import Bulk.BatchSingle
public import Bulk.BatchSplit

/-! # Repeated use of local contraction with the same frozen-volume allowance -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open Bulk.Cubic
variable {m n k N K M B : ℕ} {L r s ν lam p : ℝ}
  {u : Rows n} {v : Fin k → Fin n} {h : Rows k}
  {a : Fin n → Fin 3 → ℤ} {F : Finset (Vertex N)} {J : Edge N → Finset (Fin k)}

variable [NeZero N] {z : Space} {d : Fin 3}

theorem Layer.repeat_bound (H : Layer N K M B s r ν lam p)
    (hK : Choice.IsSparse N K s u) (hz : |z d| ≤ 1/2) (b : ℕ)
    (f : Fits (N*s) r u v h) (hR : Reserve s ν lam u a F v (B*b) J) :
    Controlled z (N*s) r h ((1-price M 1 p F z d)^b) := by
  induction b generalizing k with
  | zero => exact neutral f.laws _ _ _ (by simp)
  | succ b ih =>
    by_cases hF : F = Finset.univ
    · subst F
      exact neutral f.laws _ _ _ (one_le_pow₀ (by linarith [univ_price (N:=N) hz M 1 p]))
    rw [Nat.mul_succ,Nat.add_comm] at hR
    obtain ⟨m,l,e,Q,R,hQ,hR'⟩ := hR.split H.pos hF
    rw [pow_succ']
    refine compose f.laws e (pow_nonneg (left_nn H.rare hz _ _ _) _) ?_ ?_
    · intro y hy
      exact H.one hK hz (f.freeze (injA e) (injB e) (neAB e) y hy) hQ
    · intro x hx
      exact ih (f.freeze (injB e) (injA e) (fun i j => (neAB e j i).symm) x hx) hR'

theorem Layer.charge (H : Layer N K M B s r ν lam p)
    (hz : |z d| ≤ 1/2) (b : ℕ)
    {J : Edge N → Finset (Fin n)} (hJ : IsChoiceData N K (B*b) s r ν lam u a J)
    (hF : ∀ e : Edge N, e.1 ∉ F → J e ≠ ∅) :
    Paid (Orbit (N*s)) (exclusionDensity (N*s) r u) (line z (N*s)) (price M b p F z d) := by
  obtain ⟨Q,hQ⟩ := reserve hJ hF
  have hu : Laws u := ⟨hJ.measurable,hJ.finite⟩
  have hd := H.repeat_bound hJ.local_finite hz b (fits hu _ _) hQ
  exact Damp.paid hd (hu.density _ _) (line_meas _ _) (price_nn H.rare hz M b F)
    (price_pow H.rare hz M b F)

end Bulk.Batch
