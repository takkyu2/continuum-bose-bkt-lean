module

public import Bulk.KilnSpec

/-! # Mass of discarded strings at prescribed terminals -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Kiln
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Inward Canal Estuary
open Bay (Paths)
open BoseGas2D.Gas.LoopBounds (blocks)
open BoseGas2D.Gas (pairSum)
open Basin (fac fac_fin)
variable {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
open Cabin
variable {q M ξ : ℝ} {U₁ U₂ : Finset Space}
variable {F : Plan ha v C R L h r s A H b M D ε ξ q}


def weighted (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (E : Paths m j)
    (f : Paths n j → ℝ≥0∞) (P : Paths n j) := f P * fac (-cost v L h l E P)

def weight (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ) (E : Paths m j)
    (U₁ U₂ : Finset Space) (x y : Space) (P : Paths n j) :=
  weighted v L h l E (clean L h r ε U₁ U₂ x y) P

def value (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) :=
  ∫⁻ P, weight v L h r ε l E U₁ U₂ x y P ∂room ha L h r x y

def missed (ha : a+1 = (k+1)*(j+1)) (v : Space → ℝ≥0∞) (L h r ε : ℝ) (l : ℕ)
    (E : Paths m j) (U₁ U₂ : Finset Space) (x y : Space) :=
  ∫⁻ P, weighted v L h l E (dirt L h r ε U₁ U₂ x y) P ∂room ha L h r x y

lemma meas (hv : Measurable v) (L h r ε : ℝ) (l : ℕ) (E : Paths m j)
    (U₁ U₂ : Finset Space) (x y : Space) (n : ℕ) :
    Measurable (weight v L h r ε l E U₁ U₂ x y : Paths n j → ℝ≥0∞) :=
  (clean_meas ..).mul (density_meas hv ..)

lemma Plan.reject (F : Plan ha v C R L h r s A H b M D ε ξ q)
    (e : Pair L h r s H b D (k+1) E U₁ U₂ x y) (l : ℕ) :
    missed ha v L h r ε l E U₁ U₂ x y ≤
      ENNReal.ofReal (ξ/2) * lump ha v L h r l E x y := by
  have he := F.fail e l
  rw [kernel,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (density_meas F.meas ..) (dirt_meas ..)] at he
  have hp := mul_le_mul_right he (lump ha v L h r l E x y)
  rw [← mul_assoc,ENNReal.mul_inv_cancel (F.pos e.toLink l).ne' (F.fin l E x y),one_mul,
    mul_comm _ (ENNReal.ofReal (ξ/2))] at hp
  refine le_trans (le_of_eq ?_) hp
  exact lintegral_congr fun P => mul_comm ..

end Bulk.Kiln
