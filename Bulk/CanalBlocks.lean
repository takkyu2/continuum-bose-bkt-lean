module

public import Bulk.DockPhysical

/-! # A consecutive run of legs between prescribed boundary points -/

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

abbrev Strip (k j : ℕ) := Fin k → Leg j

def chain (Q : Space → Space → ℝ≥0∞) (z : Space) (X : Strip (k+1) j) :=
  blockKernel (blockKernel Q) X (fun _ _ => z)

lemma next (ha : a+1 = (k+1)*(j+1)) (w : Leg a) (z : Space)
    (i : Fin (k+1)) (u : Fin (j+1)) :
    blockNext (blocks ha w i) (blockNext (blocks ha w) (fun _ _ => z) i) u =
      blockNext w (fun _ => z) (Fin.cast ha.symm (finProdFinEquiv (i,u))) := by
  simp only [blockNext,blocks,Fin.val_cast,finProdFinEquiv_apply_val]
  have hi := i.isLt
  have hu := u.isLt
  have h₁ : (j+1)*(i.val+1) ≤ a+1 := by rw [ha,mul_comm (k+1)];gcongr <;> omega
  by_cases hu' : u.val + 1 < j+1
  · rw [dif_pos hu',dif_pos (by linarith)]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv_apply_val,add_right_comm]
  rw [dif_neg hu']
  have hu'' : u.val = j := by omega
  by_cases hi' : i.val + 1 < k+1
  · have h₂ : (j+1)*(i.val+1) < a+1 := by rw [ha,mul_comm (k+1)];gcongr <;> omega
    rw [dif_pos hi',dif_pos (by linarith)]
    unfold blocks
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv_apply_val,hu''];ring
  have hi'' : i.val = k := by omega
  rw [dif_neg hi',dif_neg (by rw [hu'',hi''];linarith)]

lemma chain_blocks (ha : a+1 = (k+1)*(j+1)) (w : Leg a)
    (Q : Space → Space → ℝ≥0∞) (z : Space) :
    chain Q z (blocks ha w) = blockKernel Q w (fun _ => z) := by
  let e := (finProdFinEquiv (m:=k+1) (n:=j+1)).trans (finCongr ha.symm)
  unfold chain blockKernel
  rw [← Fintype.prod_prod_type',← Equiv.prod_comp e]
  refine prod_congr rfl fun ⟨i,u⟩ _ => ?_
  rw [next]
  rfl

lemma first (ha : a+1 = (k+1)*(j+1)) (w : Leg a) :
    blocks ha w 0 0 = w 0 := by
  unfold blocks;congr 1

lemma arc_blocks (ha : a+1 = (k+1)*(j+1)) (w : Leg a) (z : Space) (L h : ℝ) :
    chain (hop L h) z (blocks ha w) = LoopBounds.arc L h h z w := by
  rw [chain_blocks,blockKernel_eq_arc]

end Bulk.Canal
