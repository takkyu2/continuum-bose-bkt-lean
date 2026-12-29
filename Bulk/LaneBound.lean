module

public import Bulk.LaneSum

/-! # A routing inequality for the interacting integral on each fiber -/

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


theorem bound [Nonempty (Fin n)] (F : Loose ha v C R L h r s A H b q D) (l : ℕ)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε) (hp : 0 ≤ ε)
    (hs : Sites L B (s*√(duration h a)) (region g f) O) (hv : Valid L h r s H b D k E G X Y σ)
    {U₀ : Finset (Fin n)} (hu₀ : G ⊆ U₀) :
    let u := mass ha v L h r s H l E G X Y σ
    (∑ π, u π) * wanted g p f ≤
      ∑ π, loaded U₀ g p f ε π (fine c q) (short c (pool L B O G X Y π)) * u π := by
  exact collect U₀ (fun S => piece F.toFit q l E G S X Y σ) _ (fun π => (book F l hv π).1)
    (fun S π => Drop c (pool L B O G X Y π) S) _
    (fun π _ hw => bill F l c hv π hs (mem_powerset.mp hw))
    (fun S => single F.toFit hh ht hp hs q l E S X Y σ hu₀)

end Bulk.Lane
