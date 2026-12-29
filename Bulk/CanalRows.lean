module

public import Bulk.CanalBlocks
public import Bulk.CanalArm

/-! # Disintegrating a family of strips at the first point -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Canal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

open BoseGas2D.Gas.LoopBounds (lintegral_pi_pi)

abbrev Matrix (r k j : ℕ) := Fin r → Strip k j

@[fun_prop] lemma blocks_meas (ha : a+1 = (k+1)*(j+1)) :
    Measurable (blocks (P:=Space) ha) := by unfold blocks;fun_prop

lemma blocks_preserve (ha : a+1 = (k+1)*(j+1)) (L : ℝ) :
    MeasurePreserving (blocks ha)
      (cellLegs L a) (Measure.pi fun _ => cellLegs L j) := by
  refine ⟨blocks_meas ha,?_⟩
  ext S hs
  rw [Measure.map_apply (blocks_meas ha) hs,← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hs.preimage (blocks_meas ha))]
  refine Eq.trans ?_ (lintegral_blocks (ν:=box L) ha (S.indicator 1)).symm
  exact lintegral_congr fun w => by simp [Set.indicator]

def rows (ha : a+1 = (k+1)*(j+1)) (P : Vec Space r) (Q : Fin r → Vec Space a) :
    Matrix r (k+1) j := fun i => blocks ha (Fin.cons (P i) (Q i))

@[fun_prop] lemma rows_meas (ha : a+1 = (k+1)*(j+1)) :
    Measurable (Function.uncurry (rows (r:=r) ha)) := by
  unfold Function.uncurry rows
  refine measurable_pi_iff.mpr fun i => (blocks_meas ha).comp ?_
  fun_prop

lemma integrate (ha : a+1 = (k+1)*(j+1)) (L : ℝ) {F : Matrix r (k+1) j → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ X : Deck.Front (k+1) r → Leg j, F (fun i u => X (i,u)) ∂Measure.pi fun _ => cellLegs L j) =
      ∫⁻ P : Vec Space r, ∫⁻ Q : Fin r → Vec Space a, F (rows ha P Q)
        ∂Measure.pi (fun _ => Measure.pi fun _ => box L) ∂Measure.pi fun _ => box L := by
  have he := (blocks_preserve ha L).comp (Unfold.measurePreserving_cons
    (fun _ : Fin (a+1) => box L))
  refine Eq.trans ?_ (Unfold.lintegral_pi_prod he hf)
  exact (lintegral_pi_pi (ν:=cellLegs L j) F).symm

end Bulk.Canal
