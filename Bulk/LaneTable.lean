module

public import Bulk.LaneRow

/-! # The matching table acts on the original labels of the permutation -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lane
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
variable {Z : Finset Point} {O : Point → Space} {X Y : Fin n → Space} {S : Finset G}


def table (F : Fit ha v C R L h r s A H) (q B : ℝ) (l : ℕ) (E : Paths m j)
    (Z : Finset Point) (O : Point → Space) (G : Finset (Fin n)) (S : Finset G)
    (X Y : Fin n → Space) (σ : Perm (Fin n)) : Table (Fin n) where
  cell i := home L B Z O (X i)
  startOK i := right G S i ∧ hazard L h r (k+1) (X i) E ≤ H ∧
    home L B Z O (X i) ∈ Z ∧ Near L (2*B) O (home L B Z O (X i)) (X i)
  endOK z i := hazard L h r (k+1) (Y i) E ≤ H ∧
    ∃ w ∈ Z, ∃ d, z = target w d ∧ Near L (3*B) O w (Y i)
  val i w := if i ∈ G then value ha v L h r s H l E (X i) (Y w) else 1
  back := back F q l E G S X Y σ
  invariant _ _ he := unchanged F q l E X Y σ (fun i hi => he i fun h => hi h.1)

lemma bounded (F : Fit ha v C R L h r s A H) (q : ℝ) (l : ℕ) (E : Paths m j)
    (hs : Sites L B (s*√(duration h a)) Z O) (S : Finset G)
    (X Y : Fin n → Space) (σ : Perm (Fin n)) :
    (table F q B l E Z O G S X Y σ).Bounded (share s C A H) := by
  refine ⟨share_pos ..,min_le_right ..,?_,?_⟩
  · intro i w
    simp only [table]
    split
    · exact ceiling F _ _ _ _
    exact le_rfl
  intro i w d he
  simp only [Table.Eligible,table] at he
  obtain ⟨⟨⟨u,rfl,_⟩,hi,hz,hx⟩,hw,z,hz',e,he,hy⟩ := he
  simp only [table,ite_eq_left u.property]
  refine floor_value F _ ⟨?_,hi,hw⟩
  rw [← Cabin.total ha]
  exact hs.reach hz hz' d e he hx hy

end Bulk.Lane
