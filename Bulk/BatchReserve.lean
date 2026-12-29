module

public import Bulk.BatchSpace

/-! # Groups in the original density retained under reindexing -/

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

structure Reserve (s ν lam : ℝ) (u : Rows n) (a : Fin n → Fin 3 → ℤ)
    (F : Finset (Vertex N)) (v : Fin k → Fin n) (B : ℕ)
    (J : Edge N → Finset (Fin k)) : Prop where
  disjoint : ∀ e e', e ≠ e' → Disjoint (J e) (J e')
  size : ∀ e, (J e).card = if e.1 ∈ F then 0 else B
  anchor : ∀ e, ∀ i ∈ J e, (fun l => (a (v i) l : ZMod N)) = vertexBox e.1
  lower : ∀ e, ∀ i ∈ J e, ∀ c : Bool, ENNReal.ofReal ((1 - ν) * s ^ 3) ≤
    volume {y | y ∈ planeBox s (a (v i) + cellStep e.2 c) ∧ ENNReal.ofReal (lam / s ^ 3) ≤ u (v i) y}

lemma reserve {Q : Edge N → Finset (Fin n)}
    (hQ : IsChoiceData N K B s r ν lam u a Q) (hF : ∀ e : Edge N, e.1 ∉ F → Q e ≠ ∅) :
    ∃ J, Reserve s ν lam u a F id B J := by
  let J := fun e : Edge N => if e.1 ∈ F then ∅ else Q e
  have hj (e) : J e ⊆ Q e := by unfold J;split <;>simp
  refine ⟨J,⟨fun e e' h => (hQ.disjoint _ _ h).mono (hj e) (hj e'),fun e => ?_,
    fun e i hi => hQ.anchor _ i (hj e hi),fun e i hi => hQ.lower _ i (hj e hi)⟩⟩
  by_cases he : e.1 ∈ F
  · simp [J,he]
  simpa [J,he] using (hQ.size e).resolve_left (hF e he)

lemma Reserve.choice (hR : Reserve s ν lam u a F v B J)
    (f : Fits (N*s) r u v h) (hN : 1 ≤ N)
    (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s) (hK : Choice.IsSparse N K s u)
    (hk : K * (64 * r ^ 3) ≤ ν * s ^ 3) :
    IsChoiceData N K B s r (2*ν) lam h (a ∘ v) J := by
  refine ⟨f.laws.meas,f.laws.mass,hR.disjoint,fun e => ?_,hR.anchor,fun e i hi c =>
    f.lower hN hs hr hrs hK hk i _ (hR.lower _ i hi c),f.sparse hK⟩
  rw [← Finset.card_eq_zero,hR.size]
  split <;>simp

lemma Reserve.full (hR : Reserve s ν lam u a F v B J) (hB : 1 ≤ B)
    (e : Edge N) (he : e.1 ∉ F) : J e ≠ ∅ := by
  rw [Ne,← Finset.card_eq_zero,hR.size,ite_eq_right he]
  omega

end Bulk.Batch
