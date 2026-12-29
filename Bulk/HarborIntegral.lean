module

public import Bulk.HarborMeas

/-! # Integrating the labels of the selected segments with fixed exterior paths -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Harbor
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

def charge (L t R D : ℝ) (O : Fin m → Space) (P : Vec Space r) (Q : Vec Space (r+p)) :=
  ∏ i, cost L t R D O (P i) (Q (Keel.left r p i))

def receipt {r p : ℕ} (v : Space → ℝ≥0∞) (L t h R D : ℝ) (O : Fin m → Space) (l j : ℕ)
    (τ : Perm (Fin (r+p))) :=
  ∫⁻ W : Paths (r+p) j, ∫⁻ P : Vec Space r, charge L t R D O P (head W) *
      gas v L h l W (target P W τ)
    ∂Measure.pi (fun _ => box L) ∂Measure.pi fun _ => cellLegs L j

lemma integrate (hv : Measurable v) (ha : a+1 = (k+1)*(j+1)) (hL : 0 < L) (hh : 0 < h)
    {D : ℝ} (hD : 0 ≤ D) (ht : t = (a+1:ℕ)*h) (hs : D*√t ≤ s)
    (O : Fin m → Space) (R : ℝ) (l : ℕ) (e : Deck.Map (Fin n) (k+1) r)
    (hn : n = r*(k+1+1)+p) (σ : Perm (Back r p)) :
    (∫⁻ Y : Paths n j, assigned L R s O e Y * full v L h l (Deck.join e hn σ) Y
      ∂Measure.pi fun _ => cellLegs L j) ≤
    receipt (r:=r) (p:=p) v L t h R D O l j (finSumFinEquiv.permCongr σ) := by
  let τ := (finSumFinEquiv : Back r p ≃ Fin (r+p)).permCongr σ
  have hm : Measurable (fun Y : Paths n j => assigned L R s O e Y * full v L h l (Deck.join e hn σ) Y) :=
    (assigned_meas _ _ _ _ _ _).mul (full_meas hv _ _ _ _ _)
  rw [Keel.decompose (line e hn) hm,receipt]
  refine lintegral_mono fun W => ?_
  refine le_trans (lintegral_mono fun X => point_le v hh L R s O l e hn σ
    (Sum.elim X W ∘ (line e hn).symm)) ?_
  have he (X : Front (k+1) r → Leg j) :
      part e (Sum.elim X W ∘ (line e hn).symm) = (fun i u => X (i,u)) := by
    funext i u
    change Sum.elim X W ((line e hn).symm (line e hn (.inl (i,u)))) = _
    rw [Equiv.symm_apply_apply];rfl
  have hw (X : Front (k+1) r → Leg j) :
      rest e hn (Sum.elim X W ∘ (line e hn).symm) = W := by funext i;simp [rest]
  simp_rw [he,hw]
  refine le_trans (Canal.product ha L (fun i => Canal.weight L h R s O (dest W i))
    (fun i => weight_meas _ _ _ _ _ _) (gas_meas L h l v W τ)).le ?_
  exact lintegral_mono fun P => mul_le_mul_left
    (prod_le_prod' fun i _ => weight_le ha hL hh hD ht hs O R (P i) (dest W i)) _

end Bulk.Harbor
