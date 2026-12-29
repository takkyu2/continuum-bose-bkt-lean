module

public import Bulk.PorchTransfer

/-! # The exterior estimate in healing-length units -/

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
open Cove Quay Basin


lemma units (hd : 0 < d) (A : ℝ) (m : ℕ) :
    m*(d*(A/√d)^3) = A^3*(m/√d) := by
  rw [div_pow,pow_succ (√d),Real.sq_sqrt hd.le]
  field_simp

lemma bound (hv : IsRepulsive v) (hi : 0 < strength v) :
    ∃ B A C : ℝ, 1 ≤ B ∧ 0 < A ∧ 0 < C ∧ ∀ d T : ℝ, 0 < d → B*d ≤ 1 → B*d ≤ T →
      critical*(√T)^3 ≤ d → ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) (hT : 0 < T) (n m k : ℕ) (X b δ : ℝ) (O : Fin m → Space),
      (n:ℝ) ≤ d*L^3 → A ≤ X → Cane.Separated L (X/√d) O → k*(1/T)*d ≤ 1 →
      0 < b → 0 < δ → δ ≤ d*b^3 →
      ∀ᶠ j in atTop, sample hv hL T n j
        (bad L (tick T j) (X/√d) b (total δ) ((C*X^3+1)*(m/√d)) O k) ≤
          4*(fac (-(2*strength v*Pier.size m d T)) * Surf.Z v L T n) := by
  obtain ⟨B,A,C,hB,hA,hC,h⟩ := Marsh.outer hv hi
  refine ⟨B,A,C,hB,hA,hC,?_⟩
  intro d T hd hd' ht hc
  filter_upwards [h d T hd hd' ht hc] with L hl
  intro hL hT n m k X b δ O hn hx ho hk hb hδ he
  have hp := hA.trans_le hx
  have hu := hl n m (X/√d) O hn (by rwa [div_mul_cancel₀ _ (by positivity : √d ≠ 0)]) ho
  rw [units hd] at hu
  refine (transfer hv hL hT ho (by positivity) (by positivity) hb hk hδ he
    (show 0 ≤ (C*X^3+1)*(m/√d) by positivity) hu).mono ?_
  intro j hj
  refine hj.trans_eq ?_
  congr 3
  unfold Pier.size;ring

end Bulk.Porch
