module

public import Bulk.AnchorPay

/-! # Integrating ordered assignments and counting the unused labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Anchor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}
open Inlet Cut Unfold
open Harbor Filter Topology

def grid (v : Space → ℝ≥0∞) (L h : ℝ) (l n j : ℕ)
    (F : Perm (Fin n) → Paths n j → ℝ≥0∞) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ Y, ∑ ρ, F ρ Y * Harbor.full v L h l ρ Y ∂Measure.pi fun _ => cellLegs L j

def total (α L t R D : ℝ) (O : Fin m → Space) (r p : ℕ) (B : Inlet.Map (r+p)) :=
  (ENNReal.ofReal α)^r * ((p ! : ℝ≥0∞)⁻¹ * ∑ τ, pay (r:=r) (p:=p) L t R D O τ B)

lemma reduce (hv : Measurable v) (ha : a+1 = (k+1)*(j+1)) (hL : 0 < L) (hh : 0 < h)
    {D : ℝ} (hD : 0 ≤ D) (ht : t = (a+1:ℕ)*h) (hs : D*√t ≤ s)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1)
    (O : Fin m → Space) (R : ℝ) (l : ℕ) (hn : n = r*(k+1+1)+p) :
    (r ! : ℝ≥0∞) * grid v L h l n j (Harbor.fee L R s α O k r) ≤
      total α L t R D O r p (wrap L (Half.steps v L h l j)) := by
  let g := fun (e : Deck.Map (Fin n) (k+1) r) (σ : Perm (Back r p)) (Y : Paths n j) =>
    assigned L R s O e Y * Harbor.full v L h l (Deck.join e hn σ) Y
  have hg (e σ) : Measurable (g e σ) :=
    (assigned_meas _ _ _ _ _ _).mul (Harbor.full_meas hv _ _ _ _ _)
  unfold grid total
  rw [mul_left_comm,← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine le_trans (b:=(n ! : ℝ≥0∞)⁻¹ * ∫⁻ Y : Paths n j, ENNReal.ofReal α ^ r *
    ∑ e, ∑ σ, g e σ Y ∂Measure.pi fun _ => cellLegs L j) ?_ ?_
  · refine mul_le_mul_right (lintegral_mono fun Y =>
      (Harbor.bits ha₀ ha₁ k r L R s O Y (fun ρ => Harbor.full v L h l ρ Y)).trans
        (mul_le_mul_right (sum_le_sum fun e _ => ?_) _)) _
    unfold g
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (Deck.sum_follows e hn _) _
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    mul_left_comm,lintegral_finsetSum _ (fun e _ => Finset.measurable_sum _ fun σ _ => hg e σ)]
  refine mul_le_mul_right ?_ _
  let A := ∑ τ, pay (r:=r) (p:=p) L t R D O τ (wrap L (Half.steps v L h l j))
  refine le_trans (b:=(n ! : ℝ≥0∞)⁻¹ * ∑ _ : Deck.Map (Fin n) (k+1) r, A) ?_ ?_
  · refine mul_le_mul_right (sum_le_sum fun e _ => ?_) _
    rw [lintegral_finsetSum _ (fun σ _ => hg e σ)]
    unfold A
    rw [← Equiv.sum_comp (finSumFinEquiv : Back r p ≃ Fin (r+p)).permCongr]
    refine sum_le_sum fun σ _ => ?_
    exact (Harbor.integrate hv ha hL hh hD ht hs O R l e hn σ).trans_eq
      (receipt_eq hv hL hh t R D O l j _)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact le_of_eq <| congrArg (· * A) (Keel.discount (n:=n) (m:=p) (Fin r × Fin (k+1+1)) (by simpa using hn))

end Bulk.Anchor
