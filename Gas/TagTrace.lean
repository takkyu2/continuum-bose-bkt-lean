module

public import Gas.TagDetach
public import Gas.TagUpper
import BoseGas2D.Gas.LoopBoundsHeat
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.UnfoldGrid

/-! # Reversing the one-particle ratio via the symmetric heat kernel -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Tag

open Cut Disk LoopBounds Limit

variable {ρ L T t : ℝ} {n : ℕ}

def remove (X : Fin (n+1) → Plane) (p : Fin (n+1)) : Fin n → Plane :=
  fun i => X (swap 0 p i.succ)

theorem tail (X : Fin (n+1) → Plane) : remove X 0 = fun i => X i.succ := by
  ext i; simp [remove]

theorem cut_label (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t)
    (X : Fin (n+1) → Plane) (p : Fin (n+1)) (π : Perm (Fin n)) :
    (∑' u : Fin (n+1) → Fin 2 → ℤ, lifted ρ L t X
      (move L ⟨Perm.decomposeFin.symm (p,π),u⟩ X)) ≤
    pheat L t (X p - X 0) *
      ∑' u : Fin n → Fin 2 → ℤ, lifted ρ L t (remove X 0) (move L ⟨π,u⟩ (remove X p)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2 → ℤ)).tsum_eq, ENNReal.tsum_prod',
    pheat,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  have h1 : (Fin.cons (X 0) (remove X 0) : Fin (n+1) → Plane) = X := by
    rw [tail]
    exact Fin.cons_self_tail X
  have h2 : (Fin.cons (X p + period L a) (move L ⟨π,u⟩ (remove X p)) :
      Fin (n+1) → Plane) = move L ⟨Perm.decomposeFin.symm (p,π),
        (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2 → ℤ)) (a,u)⟩ X := by
    funext i
    cases i using Fin.cases <;> simp [move,remove,Fin.consEquiv]
  have h := detach hρ L ht (X 0) (X p + period L a) (remove X 0) (move L ⟨π,u⟩ (remove X p))
  rw [h1,h2,add_sub_right_comm] at h
  exact h

theorem cut_all (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X : Fin (n+1) → Plane) :
    symHeat ρ L t X X ≤ ∑ p : Fin (n+1),
      pheat L t (X p - X 0) * symHeat ρ L t (remove X 0) (remove X p) := by
  unfold symHeat Block.mass
  simp_rw [tsum_move]
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ => cut_label hρ L ht X p π

/-- One summand, with the kernel symmetrized by arithmetic mean. -/
def diagonal (ρ L t : ℝ) (p : Fin (n+1)) (X : Fin (n+1) → Plane) : ℝ≥0∞ :=
  pheat L t (X p - X 0) * symHeat ρ L t (remove X 0) (remove X 0)

theorem swap_diagonal (ρ L t : ℝ) (p : Fin (n+1)) (X : Fin (n+1) → Plane) :
    diagonal ρ L t p (X ∘ swap 0 p) =
      pheat L t (X p - X 0) * symHeat ρ L t (remove X p) (remove X p) := by
  unfold diagonal
  rw [tail,Function.comp_apply,Function.comp_apply,swap_apply_right,swap_apply_left,pheat_sub_comm]
  rfl

theorem measurable_diag (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (p : Fin (n+1)) :
    Measurable (diagonal ρ L t p) := by
  have hm : Measurable (fun X : Fin (n+1) → Plane => remove X 0) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  exact ((measurable_pheat L t).comp ((measurable_pi_apply p).sub (measurable_pi_apply 0))).mul
    (measurable_two (measurable_symHeat hρ hL ht) hm hm)

theorem trace_le (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    (∫⁻ X, symHeat ρ L t X X ∂cellVol L (n+1)) ≤
      ∑ p : Fin (n+1), ∫⁻ X, diagonal ρ L t p X ∂cellVol L (n+1) := by
  have hm (p : Fin (n+1)) := measurable_diag hρ hL ht p
  have he (p : Fin (n+1)) : ∫⁻ X, diagonal ρ L t p (X ∘ swap 0 p) ∂cellVol L (n+1) =
      ∫⁻ X, diagonal ρ L t p X ∂cellVol L (n+1) := by
    rw [cellVol,Unfold.restrict_cell_pi]
    exact lintegral_comp_relabel (swap 0 p) _
  rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,Finset.mul_sum]
  have hr : ∀ p : Fin (n+1), 2 * (∫⁻ X, diagonal ρ L t p X ∂cellVol L (n+1)) =
      ∫⁻ X, diagonal ρ L t p X + diagonal ρ L t p (X ∘ swap 0 p) ∂cellVol L (n+1) := by
    intro p
    rw [lintegral_add_left (hm p),he,two_mul]
  simp_rw [hr]
  have hsum (p : Fin (n+1)) :
      Measurable fun X => diagonal ρ L t p X + diagonal ρ L t p (X ∘ swap 0 p) :=
    (hm p).add ((hm p).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (swap 0 p i)))
  rw [← lintegral_finsetSum _ fun p _ => hsum p]
  refine lintegral_mono fun X => (mul_le_mul_right (cut_all hρ L ht X) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [swap_diagonal,diagonal,← mul_add,mul_left_comm]
  exact mul_le_mul_right (symHeat_am hρ hL ht _ _) _

end BoseGas2D.Gas.Tag
