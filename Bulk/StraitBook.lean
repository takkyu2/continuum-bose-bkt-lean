module

public import Bulk.StraitMeas

/-! # Holding the entire long cycle fixed when short loops are exchanged -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R H c δ θ C ε α η K I B M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

open Fairway (take ids others due)
open BoseGas2D.Gas.Tag (mapped card_block)
variable {A : ℕ} {D : Paths (i+1) j} {X₀ : Paths k j}

def head (k : ℕ) (D : Paths (i+1) j) := take k (finRotate (i+1)) 0 D

def rest (G : Model (Leg j)) (k : ℕ) (D : Paths (i+1) j) :=
  field G D - field G (head k D)

lemma complete (G : Model (Leg j)) (k : ℕ) (D : Paths (i+1) j) :
    field G (head k D) + rest G k D = field G D := by
  unfold rest;abel

omit [DecidableEq ι] in
lemma debt_join (G : Model (Leg j)) (P : Paths k j) (D : Paths (i+1) j) (X : ι → Leg j) :
    debt G P (Sum.elim D X) = debt G P D + amt (field G P) X := by
  unfold debt;rw [amt_join];ring

lemma take_join (k : ℕ) (D : Paths (i+1) j) (π : Perm ι) (X : ι → Leg j) :
    take k (sumCongr (finRotate (i+1)) π) (Sum.inl 0) (Sum.elim D X) = head k D :=
  take_map k Function.Embedding.inl (finRotate (i+1)) _ (fun _ => rfl) 0 (Sum.elim D X)

lemma left_view (G : Model (Leg j)) (hk : k < i+1) (hq : q ≤ k)
    (A : ℕ) (H : ℝ) (D : Paths (i+1) j) :
    view G (left G q k H) A D = keep A (i+1) q (field G (head k D)) (rest G k D) H
      (debt G (head k D) D) := by
  funext ι _ _ π X
  simp only [view,left,card_block,hk,↓reduceIte,take_join,keep,complete,debt_join,short_join,
    show ¬i+1 ≤ q by omega,zero_add]

lemma right_view (G : Model (Leg j)) (hk : k < i+1) (q A : ℕ) (H : ℝ) (D : Paths (i+1) j) :
    view G (right G q k H) A D = earnedBack G A (i+1) q (field G (head k D)) (rest G k D) H
      (debt G (head k D) D) := by
  funext ι _ _ π X
  simp only [view,right,card_block,hk,↓reduceIte,take_join,earnedBack,complete,debt_join,
    field_join,show field G D+field G X-field G (head k D) = rest G k D+field G X by
      unfold rest;abel]

theorem change_book (hR : Reverse C p) (hq : 1 ≤ q) (hk : q ≤ k)
    (hc : ∀ i, k < i+1 → ∀ D : Paths (i+1) j,
      Control G q (field G (head k D)) (rest G k D) δ ∧ fee G q (field G (head k D)) ≤ C)
    (hd : p*δ ≤ 1) (hn : m+p*q ≤ N) (A : ℕ) (H : ℝ) :
    book G A m (left G q k H) ≤ book G A N (right G q k H) := by
  refine compare (lawful_left ..) (lawful_right ..) (by omega) fun i hi D => ?_
  by_cases h : k < i+1
  · rw [left_view G h hk,right_view G h]
    obtain ⟨h₁,h₂⟩ := hc i h D
    have hp : p ≤ p*q := Nat.le_mul_of_pos_right _ hq
    exact restore hR h₁ hd h₂ (by omega) (by omega) _ _ _ _
  simp [total,part,view,left,card_block,h,right]

end Bulk.Strait
