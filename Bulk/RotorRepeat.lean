module

public import Bulk.RotorSingle
public import Bulk.BatchSplit

/-! # Linear growth in the number of binary shifts across batches -/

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

lemma null_gauge (z : Space) (l : ℕ) (L r : ℝ) (h : Rows k) :
    Gauge z l L r h 0 := by
  intro f hf
  rw [zero_mul]
  exact integral_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (hf.nn _ _)

lemma neutral_gauge (z : Space) (L r : ℝ) {h : Rows k} (hh : Laws h) :
    Gauge z 0 L r h 1 := by
  intro f hf
  have hd : Weight (base L r h) := (hh.density L r).weight
  rw [one_mul]
  refine integral_mono hd.int (hf.int hd (line_meas _ _)) fun x => ?_
  by_cases he : base L r h x = 0
  · simp [he]
  exact le_mul_of_one_le_right (hd.nn x) (hf.floor x he _)

lemma repeat_groups (H : Layer N K M B s r ν lam p)
    (hK : Choice.IsSparse N K s u) (hb : 0 ≤ b)
    (hz : Function.Injective (code z)) (hl : 1 ≤ l) (j : ℕ)
    (f : Fits (N*s) r u v h) (hR : Reserve s ν lam u a F v (B*j) J) :
    Gauge z (l*j) (N*s) r h ((floorMass M l p b z F)^j) := by
  induction j generalizing k with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact neutral_gauge _ _ _ f.laws
  | succ j ih =>
    by_cases hF : F = Finset.univ
    · subst F
      rw [floor_univ H.rare hb hz hl,zero_pow (by omega)]
      exact null_gauge _ _ _ _ _
    rw [Nat.mul_succ,Nat.add_comm] at hR
    obtain ⟨m,k,e,Q,R,hQ,hR'⟩ := hR.split H.pos hF
    rw [pow_succ',Nat.mul_succ,Nat.add_comm]
    refine Roll.compose f.laws e (pow_nonneg (floor_nn H.rare hb _ _ _ _) _) ?_ ?_
    · intro y hy
      exact single H hK hb hz hl (f.freeze (injA e) (injB e) (neAB e) y hy) hQ
    · intro x hx
      exact ih (f.freeze (injB e) (injA e) (fun i j => (neAB e j i).symm) x hx) hR'

theorem packed (H : Layer N K M B s r ν lam p) (hb : 0 ≤ b)
    (hz : Function.Injective (code z)) (hl : 1 ≤ l) (j : ℕ)
    {J : Edge N → Finset (Fin n)} (hJ : IsChoiceData N K (B*j) s r ν lam u a J)
    (hF : ∀ e : Edge N, e.1 ∉ F → J e ≠ ∅) :
    Gauge z (l*j) (N*s) r u ((floorMass M l p b z F)^j) := by
  obtain ⟨Q,hQ⟩ := reserve hJ hF
  exact repeat_groups H hJ.local_finite hb hz hl j
    (fits ⟨hJ.measurable,hJ.finite⟩ _ _) hQ

end Bulk.Roll
