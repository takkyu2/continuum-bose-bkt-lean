module

public import Bulk.YardPoor

/-! # A pointwise payment in terms of the full configuration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Yard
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
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}


lemma monotone {F H : Point → Prop} (hK : K ≤ 1)
    (hu : ∀ z, F z → H z) (π : Perm (Fin n)) (g p f : ℕ) (ε : ℝ) :
    loaded W g p f ε π K F ≤ loaded W g p f ε π K H := by
  refine add_le_add le_rfl (sum_le_sum fun T _ => mul_le_mul_right (Finset.prod_le_prod fun z _ => ?_) _)
  by_cases he : F z
  · rw [ite_eq_left he,ite_eq_left (hu z he)]
  rw [ite_eq_right he]
  split
  · exact hK
  exact le_rfl

def payment (L h B r u H b D : ℝ) (c k g p f : ℕ) (ε : ℝ) (K : ℝ≥0∞)
    (W : Finset (Fin n)) (O : Point → Space) (π : Perm (Fin n)) (P : Paths n j) :=
  loaded W g p f ε π K (poor L h B r u H b D c k W O π P)

lemma View.pay (a₁ : View k W G σ X Y Z π P)
    (hg : Peak L h r s H b D k W π P G) (hh : 0 < h)
    (ht : u ≤ s*√(((k+1:ℕ):ℝ)*duration h j)) (hr : u ≤ r) (hu : u ≤ B)
    (hK : K ≤ 1) (O : Point → Space) (c g p f : ℕ) (ε : ℝ) :
    loaded W g p f ε π K (short c (pool L B O G X Y π)) ≤
      payment L h B r u H b D c k g p f ε K W O π P :=
  monotone hK (fun _ h => a₁.poor hg hh ht hr hu h) ..

end Bulk.Yard
