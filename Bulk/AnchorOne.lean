module

public import Bulk.HarborIntegral

/-! # The integrated single-leg kernel with fixed endpoints -/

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

def toro (L h : ℝ) (y z : Space) (w : Vec Space j) :=
  LoopBounds.arc L h h z (Fin.cons y w : Leg j)

def plane (L h : ℝ) (y z : Space) (w : Vec Space j) :=
  ∑' u, legKernel (Bulk.heat h) (Fin.cons y w : Leg j) (fun _ => z + period L u)

def translate (L : ℝ) (u : Fin j → Fin 3 → ℤ) (w : Vec Space j) :=
  fun i => w i + period L (u i)

lemma toro_meas (L h : ℝ) (y z : Space) (j : ℕ) : Measurable (toro (j:=j) L h y z) := by
  unfold toro;fun_prop

lemma plane_meas (L h : ℝ) (y z : Space) (j : ℕ) : Measurable (plane (j:=j) L h y z) :=
  Measurable.tsum fun _ => by fun_prop

lemma one (hL : 0 < L) (hh : 0 < h) (y z : Space) {G : Vec Space j → ℝ≥0∞}
    (hg : Measurable G) (hp : ∀ u w, G (translate L u w) = G w) :
    (∫⁻ w, toro L h y z w * G w ∂Measure.pi fun _ => box L) =
      ∫⁻ w, plane L h y z w * G w := by
  let F := fun w : Leg j => G (fun i => w i.succ)
  have hf : Measurable F := hg.comp (by fun_prop)
  have hi : Invariant L F := fun w u => hp (fun i => u i.succ) _
  have ht := Canal.lift hL hh hf hi y z
  have hw : Measurable (fun w => LoopBounds.arc L h h z w * F w) := Measurable.mul (by fun_prop) hf
  rw [bridge,Canal.start _ _ hw] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · simp [F,toro]
  unfold plane armIntegral
  simp_rw [← ENNReal.tsum_mul_right]
  have hm (u : Fin 3 → ℤ) : Measurable (fun w : Vec Space j =>
      legKernel (Bulk.heat h) (Fin.cons y w : Leg j) (fun _ => z+period L u)*G w) :=
    Measurable.mul (by fun_prop) hg
  rw [lintegral_tsum fun u => (hm u).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_startLegs _ _ (by fun_prop)]
  simp [F]

end Bulk.Anchor
