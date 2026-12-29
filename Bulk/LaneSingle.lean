module

public import Bulk.LaneBook
public import Bulk.TallyTable

/-! # The finite routing bound for one exceptional set -/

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


def wanted (g p f : ℕ) := ENNReal.ofReal (3 * (p:ℝ) * vol g f)

lemma single [Nonempty (Fin n)] (F : Fit ha v C R L h r s A H)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε) (hp : 0 ≤ ε)
    (hs : Sites L B (s*√(duration h a)) (region g f) O)
    (q : ℝ) (l : ℕ) (E : Paths m j) (S : Finset G) (X Y : Fin n → Space) (σ : Perm (Fin n))
    {U₀ : Finset (Fin n)} (hu₀ : G ⊆ U₀) :
    let w := piece F q l E G S X Y σ
    (∑ π, w π) * wanted g p f ≤ (∑ π, w π * ENNReal.ofReal (Tally.score U₀ π)) +
      ∑ W ∈ (region g f).powerset, toll g p f ε W *
        ∑ π, if ∀ z ∈ W, Drop c (pool L B O G X Y π) S z then w π else 0 := by
  have hsup : ∀ i, (table F q B l E (region g f) O G S X Y σ).startOK i → i ∈ U₀ := by
    intro i hi
    obtain ⟨u,rfl,_⟩ := hi.1
    exact hu₀ u.property
  have hh' := Tally.table (j:=f) (bounded F q l E hs S X Y σ) hh U₀ hsup
    (fun π => Drop c (pool L B O G X Y π) S) hp ht
  simp only [exact_mass] at hh'
  apply hh'
  intro π he z hz hd
  have hu : Legal L h r s H k E G X Y σ π := by
    by_contra ha'
    exact he (ite_eq_right ha')
  exact supply F q l hs hu hz (not_lt.mp hd)

end Bulk.Lane
