module

public import Bulk.PorchPoint

/-! # Advance by one mesh step with the permutation at the seam -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Porch
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
open BoseGas2D.Gas (pairSum pairSum_comp links lintegral_comp_relabel)
open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi blockKernel blockNext)
open Harbor


def turn (π : Perm (Fin n)) (j : ℕ) : Perm (Fin n × Fin (j+1)) :=
  Equiv.ofBijective (fun p => ((if p.2.val+1 < j+1 then p.1 else π p.1),finRotate _ p.2))
    (Finite.injective_iff_bijective.mp (by
      rintro ⟨x,i⟩ ⟨y,w⟩ h
      have hx : (if i.val+1 < j+1 then x else π x) = (if w.val+1 < j+1 then y else π y) :=
        congrArg Prod.fst h
      have he : i = w := (finRotate _).injective (congrArg Prod.snd h)
      subst w
      split at hx
      · exact Prod.ext hx rfl
      exact Prod.ext (π.injective hx) rfl))

def rotate (π : Perm (Fin n)) (Y : Paths n j) : Paths n j :=
  fun i u => Y (turn π j (i,u)).1 (turn π j (i,u)).2

lemma shift (π : Perm (Fin n)) (Y : Paths n j) (i : Fin n) (u : Fin (j+1)) :
    rotate π Y i u = blockNext (Y i) (Y (π i)) u := by
  change Y (if u.val+1 < j+1 then i else π i) (finRotate _ u) = _
  unfold blockNext
  by_cases h : u.val+1 < j+1
  · rw [ite_eq_left h,dif_pos h]
    congr 1;apply Fin.ext
    rw [coe_finRotate]
    simp [Fin.ext_iff,show u.val ≠ j by omega]
  rw [ite_eq_right h,dif_neg h,show u = Fin.last j from Fin.ext (by simp;omega),finRotate_last]

lemma preserve (L : ℝ) (π : Perm (Fin n)) (F : Paths n j → ℝ≥0∞) :
    (∫⁻ Y, F (rotate π Y) ∂Measure.pi fun _ => cellLegs L j) =
      ∫⁻ Y, F Y ∂Measure.pi fun _ => cellLegs L j := by
  unfold cellLegs
  rw [lintegral_pi_pi,lintegral_pi_pi (ν:=volume.restrict (cell L)) F]
  conv_rhs => rw [← lintegral_comp_relabel (turn π j)]
  rfl

end Bulk.Porch
