module

public import Bulk.SideTotal

/-! # The bound holds at each exterior configuration and set of origins -/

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


lemma slice [Nonempty (Fin n)] (F : Loose ha v C R L h r s A H (b/3) q D) (l : ℕ)
    (hh : Calibrated g p) (ht : Tail p c (share s C A H) ε) (hp : 0 ≤ ε)
    (hs : Sites L B (s*√(duration h a)) (region g f) O)
    (ht' : u ≤ s*√(duration h a)) (hu : u ≤ B) (hq : fine c q ≤ 1)
    (W : Finset (Fin n)) (Z : Paths (spare σ k G).card j) (X : G → Space) :
    let M := parcel (j:=j) v L h r s H b D l k W G
    let P := payment (j:=j) L h B r u H b D c k g p f ε (fine c q) W O
    (∑ π, inner ha L W G σ Z X M π) * wanted g p f ≤
      ∑ π, inner ha L W G σ Z X (fun τ Q => P τ Q * M τ Q) π := by
  intro M P
  by_cases hr : Ready L h r s H b D k W G σ Z X
  · have hn := ht'.trans F.ratio
    rw [Cabin.total ha] at ht'
    refine le_trans ?_ (sum_le_sum (s:=univ)
      fun π _ => lower F.toFit l Z X ht' hn hu hq O c g p f ε b D W π)
    change (∑ π, inner ha L W G σ Z X (parcel v L h r s H b D l k W G) π) * _ ≤ _
    simp only [mass_eq F.toFit l hr,← mul_sum,mul_assoc]
    obtain ⟨τ,Q,he,hg⟩ := hr
    have hm := Lane.bound F l hh ht hp hs (he.valid hg.1)
      (show G ⊆ W from fun _ h => (mem_starts.mp (he.sub h)).1)
    refine le_trans (mul_le_mul_right hm (outer v L h l σ k G Z X)) ?_
    rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (mul_left_comm ..)
  simp [M,zero_eq ha v l hr]

end Bulk.Side
