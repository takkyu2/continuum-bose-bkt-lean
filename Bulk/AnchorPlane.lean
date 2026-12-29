module

public import Bulk.AnchorOne
public import Bulk.AnchorFamily

/-! # Restoring the interacting kernel before summing the exterior permutations -/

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

def damp (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (P : Vec Space n) (W : Vec (Vec Space j) n) :=
  fac (-pairSum (legEnergy v L h l) (consPath P W))

lemma damp_meas (hv : Measurable v) (L h : ℝ) (l j : ℕ) (P : Vec Space n) :
    Measurable (damp (j:=j) v L h l P) :=
  (((Unfold.measurable_pairSum hv _ _ _).comp (measurable_consPath_right P)).neg.exp).ennreal_ofReal

lemma stable (L h : ℝ) (l : ℕ) (P : Vec Space n) (W : Vec (Vec Space j) n)
    (u : Fin n → Fin j → Fin 3 → ℤ) :
    damp v L h l P (fun i => translate L (u i) (W i)) = damp v L h l P W := by
  let a (i : Fin n) : Fin (j+1) → Fin 3 → ℤ := Fin.cons 0 (u i)
  have he : consPath P (fun i => translate L (u i) (W i)) =
      fun i k => consPath P W i k + period L (a i k) := by
    funext i k
    cases k using Fin.cases <;>simp [a,consPath,translate,period_zero]
  rw [damp,he,pairSum_add_period];rfl

lemma restore (hv : Measurable v) (hh : 0 < h) (L : ℝ) (l j : ℕ) (P Q : Vec Space n) :
    (∫⁻ W : Vec (Vec Space j) n, (∏ i, plane L h (P i) (Q i) (W i)) * damp v L h l P W) =
      wrap L (Half.steps v L h l j) P Q := by
  let U := energy (ι:=Fin n) v L l
  let R (u : Fin n → Fin 3 → ℤ) : Vec Space n := fun i => Q i + period L (u i)
  have hu : Measurable U := Unfold.measurable_energy hv _ _
  have hm (u) : Measurable (fun W : Vec (Vec Space j) n =>
      pathWeight U h (consPath P W) (R u)) :=
    (measurable_pathWeight hu _ _ _).comp (measurable_consPath_right P)
  have he (W : Vec (Vec Space j) n) : (∏ i, plane L h (P i) (Q i) (W i)) * damp v L h l P W =
      ∑' u, pathWeight U h (consPath P W) (R u) := by
    unfold plane damp
    rw [ennreal_prod_tsum n (fun i u => legKernel (Bulk.heat h) (Fin.cons (P i) (W i) : Leg j)
        (fun _ => Q i + period L u)),← ENNReal.tsum_mul_right,pairSum_legEnergy,← neg_mul]
    rfl
  simp_rw [he]
  rw [lintegral_tsum (fun u => (hm u).aemeasurable)]
  exact tsum_congr fun u => (ofReal_gridKernel hu (Unfold.energy_nonneg _ _ _) hh (R u) j P).symm

end Bulk.Anchor
