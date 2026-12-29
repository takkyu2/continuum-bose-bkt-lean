module

public import Bulk.CanalProduct
public import Bulk.CanalFar

/-! # A uniform estimate on a flagged row conditional on its endpoints -/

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

def weight (L h R s : ℝ) (O : Fin m → Space) (z : Space) (X : Strip (k+1) j) :=
  chain (hop L h) z X * Deck.flag (Fail L R s O X z)

def cost (L t R D : ℝ) (O : Fin m → Space) (y z : Space) :=
  ENNReal.ofReal (rate D) * (Keel.test (Mast.Far L R 0 O) y z * hop L (2*t) y z)

lemma weight_le (ha : a+1 = (k+1)*(j+1)) (hL : 0 < L) (hh : 0 < h)
    {D : ℝ} (hD : 0 ≤ D) (ht : t = (a+1:ℕ)*h) (hs : D*√t ≤ s)
    (O : Fin m → Space) (R : ℝ) (y z : Space) :
    law ha L (weight L h R s O z) y ≤ cost L t R D O y z := by
  subst t
  have hm : Measurable (fun w : Leg a => weight L h R s O z (blocks ha w)) := by
    simp only [weight,arc_blocks]
    exact Measurable.mul (by fun_prop) (Measurable.ite
      (fail_meas (blocks_meas ha) measurable_const L R s O) measurable_const measurable_const)
  by_cases hx : Mast.At L R O y
  · have hf : Mast.Far L R 0 O y z := ⟨Or.inl hx,Unfold.torusNorm_nonneg _ _⟩
    rw [cost,Keel.test,Deck.flag,if_pos hf,one_mul]
    refine le_trans ?_ (tail hL hh hD y z a)
    unfold law bridge
    refine lintegral_mono fun w => ?_
    rw [weight,arc_blocks]
    refine mul_le_mul_right ?_ _
    unfold out Deck.flag
    split
    · rename_i he
      obtain ⟨i,l,hl⟩ := escapes_wide ha he.2
      exact le_of_eq (if_pos (show Wide L (D*√((a+1:ℕ)*h)) z w from
        ⟨i,l,hs.trans_lt hl⟩)).symm
    exact zero_le
  rw [law,start _ _ hm]
  refine le_trans (b:=0) ?_ zero_le
  rw [← lintegral_zero (μ:=Measure.pi fun _ : Fin a => box L)]
  refine lintegral_mono fun X => ?_
  simp [weight,Deck.flag,Fail,first,hx]

end Bulk.Canal
