module

public import Gas.Bundles

/-! # Transpose a planar probe, including the conditioning variable -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open BoseGas2D.Gas.Phase Planar

def flipEdge (n : ℕ) : Equiv.Perm (Edge n) where
  toFun e := (e.1.swap,match e.2 with | .east => .north | .north => .east)
  invFun e := (e.1.swap,match e.2 with | .east => .north | .north => .east)
  left_inv := by rintro ⟨x,_|_⟩ <;> rfl
  right_inv := by rintro ⟨x,_|_⟩ <;> rfl

def flipPlane (z : Gas.Plane) : Gas.Plane := WithLp.toLp 2 ![z 1,z 0]

def flipCoins (n M : ℕ) : Equiv.Perm (Coins n M) :=
  Equiv.arrowCongr (flipEdge n).symm (Equiv.refl _)

theorem flip_div (m : Mask n) (l : Coins n M) (b : Vertex n) :
    divergence (current (m ∘ flipEdge n) (flipCoins n M l)) b =
      divergence (current m l) b.swap := by
  unfold divergence
  conv_rhs => rw [← Equiv.sum_comp (flipEdge n)]
  refine sum_congr rfl fun e _ => ?_
  have ht : target (flipEdge n e) = (target e).swap := by
    obtain ⟨x,_|_⟩ := e <;> rfl
  rw [ht, show (flipEdge n e).1 = e.1.swap by rfl]
  simp only [Prod.swap_inj]
  rfl

theorem flip_ph (z : Gas.Plane) (m : Mask n) (l : Coins n M) :
    ph (flipPlane z) (m ∘ flipEdge n) (flipCoins n M l) = ph z m l := by
  unfold ph flux
  conv_rhs => rw [← Equiv.sum_comp (flipEdge n)]
  congr 1
  exact sum_congr rfl fun ⟨_,d⟩ _ => by cases d <;> rfl

theorem flip_damp {z : Gas.Plane} {q : ℝ} (m : Mask n)
    (h : damp M (flipPlane z) (m ∘ flipEdge n) q) : damp M z m q := by
  intro g hg
  have he := h (fun d => g (d ∘ Prod.swap)) (fun d => hg _)
  rw [← Equiv.sum_comp (flipCoins n M)] at he
  have hd (l : Coins n M) :
      divergence (current (m ∘ flipEdge n) (flipCoins n M l)) ∘ Prod.swap =
        divergence (current m l) := by
    funext b
    rw [Function.comp_apply,flip_div,Prod.swap_swap]
  simpa only [flip_ph, hd] using he

end Bulk.Vector
