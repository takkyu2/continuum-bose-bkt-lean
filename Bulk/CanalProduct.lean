module

public import Bulk.CanalRows

/-! # Integrating independent path tests with all initial points retained -/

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

def law (ha : a+1 = (k+1)*(j+1)) (L : ℝ) (F : Strip (k+1) j → ℝ≥0∞) (y : Space) :=
  ∫⁻ w, F (blocks ha w) ∂pinned y L a

lemma product (ha : a+1 = (k+1)*(j+1)) (L : ℝ)
    (F : Fin r → Strip (k+1) j → ℝ≥0∞) (hf : ∀ i, Measurable (F i))
    {G : Vec Space r → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ X : Deck.Front (k+1) r → Leg j, (∏ i, F i (fun u => X (i,u))) *
      G (fun i => X (i,0) 0) ∂Measure.pi fun _ => cellLegs L j) =
      ∫⁻ P, (∏ i, law ha L (F i) (P i)) * G P ∂Measure.pi fun _ => box L := by
  let M (X : Matrix r (k+1) j) := (∏ i, F i (X i)) * G (fun i => X i 0 0)
  have hm : Measurable M := by
    exact (Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))).mul
      (hg.comp (show Measurable (fun X : Matrix r (k+1) j => fun i => X i 0 0) by fun_prop))
  refine Eq.trans (integrate ha L hm) (lintegral_congr fun P => ?_)
  have he (Q : Fin r → Vec Space a) : (fun i => rows ha P Q i 0 0) = P := by
    ext i;simp [rows,first]
  unfold M
  simp_rw [he]
  let f (i : Fin r) (u : Vec Space a) := F i (blocks ha (Fin.cons (P i) u))
  have ht (i) : Measurable (f i) := (hf i).comp ((blocks_meas ha).comp (by fun_prop))
  have hx : Measurable (fun Q : Fin r → Vec Space a => ∏ i, f i (Q i)) :=
    Finset.measurable_prod _ (fun i _ => (ht i).comp (measurable_pi_apply i))
  change (∫⁻ Q : Fin r → Vec Space a, (∏ i, f i (Q i)) * G P
    ∂Measure.pi fun _ => Measure.pi fun _ => box L) = _
  rw [lintegral_mul_const _ hx,BoseGas2D.Gas.LoopBounds.lintegral_pi_pi,Keel.array f ht]
  refine congrArg (· * G P) (prod_congr rfl fun i _ => ?_)
  exact (start (P i) L ((hf i).comp (blocks_meas ha))).symm

end Bulk.Canal
