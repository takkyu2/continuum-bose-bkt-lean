module

public import Bulk.SideClass
public import Bulk.SideCombine

/-! # Summing over all permutations at a fixed maximal set -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Side
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}


def sumAll (L : ℝ) (F : Perm (Fin n) → Paths n j → ℝ≥0∞) :=
  ∑ π, ∫⁻ P, F π P ∂Law L n j

lemma sector [Nonempty (Fin n)] (F : Loose ha v C R L h r s A H (b/3) q D) (l : ℕ)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε) (hp : 0 ≤ ε)
    (hs : Sites L B (s*√(duration h a)) (region g f) O)
    (ht' : u ≤ s*√(duration h a)) (hu : u ≤ B) (hq : fine c q ≤ 1)
    (W G : Finset (Fin n)) :
    let M := parcel (j:=j) v L h r s H b D l k W G
    let P := payment (j:=j) L h B r u H b D c k g p f ε (fine c q) W O
    sumAll L M * wanted g p f ≤ sumAll L (fun τ Q => P τ Q * M τ Q) := by
  intro M P
  have hz (π : Perm (Fin n)) (hn : ¬ G ⊆ starts π (k+1) W) (Q : Paths n j) :
      M π Q = 0 := ite_eq_right (fun he => hn he.1.sub)
  have hm (π : Perm (Fin n)) : Measurable (M π) := parcel_meas F.meas ..
  have hp' (π : Perm (Fin n)) : Measurable (P π) := payment_meas ..
  apply classes (G:=G) (W:=W) (k:=k)
  · intro π hn; simp only [hz π hn,lintegral_zero]
  · intro π hn; simp only [hz π hn,mul_zero,lintegral_zero]
  intro σ
  exact money ha L W G σ hm (fun π => (hp' π).mul (hm π)) fun z =>
    slice F l hh ht hp hs ht' hu hq W z.1 z.2

end Bulk.Side
