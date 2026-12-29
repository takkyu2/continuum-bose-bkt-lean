module

public import Bulk.ShoreBead

/-! # Local counting inequalities at finite time resolution -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shore
open MeasureTheory Finset
open scoped ENNReal Nat
variable {Y : ℕ → ℝ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞} {P : ℕ → ℝ}
  {a b t q L r x D ε C T : ℝ} {B n k i m j : ℕ} {v : Space → ℝ≥0∞}
open Filter Topology Limit
open BoseGas2D.Gas (links pairSum)
variable {f : Space → ℝ}

def good (B n : ℕ) (P : ℕ → ℝ) (a : ℝ) (Y : ℕ → ℝ → ℝ) (Z : ℝ) : Prop :=
  Y n a ≤ Z ∧ max a 0 * Y n a ≤
    ∑ i ∈ range (min n B), P i * Y (n-(i+1)) (a-((i+1:ℕ):ℝ))

def times (v : Space → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) : Tag.Kernel n :=
  gridKernel (energy v L m) (1 / T / (j + 1)) j

lemma grid (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hf : Measurable f) (hp : ∀ x u, f (x+period L u) = f x)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (m j B n : ℕ) (a : ℝ) :
    good B n (price L T f) a (fun k y => event L B f y (times v L T m j k))
      (Tag.mass L (times v L T m j n) (fun _ => 1)) := by
  let h := 1 / T / (j+1:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht := one_div_pos.mpr hT
  have hk (k : ℕ) : IsDominated (1/T) (times v L T m j k) :=
    isDominated_gridKernel hv.measurable L ht m j
  have hM := measurable_legKernel (measurable_periodicHeat L hh.le) j
  have hE := measurable_legEnergy hv.measurable L h m j
  constructor
  · have hu := tail_le (ν:=cellLegs L j) (M:=legKernel (periodicHeat L h))
      (E:=legEnergy v L h m) (B:=B) (f:=start f) (n:=n) (a:=a)
    rw [event_eq hv.measurable hL hT hf hp,base_eq hv.measurable hL hT] at hu
    exact (ENNReal.ofReal_le_ofReal_iff (Tag.mass_nonneg (hk n) (fun _ => zero_le_one))).mp hu
  · have hu := peel (ν:=cellLegs L j) (B:=B) hM hE
      (legEnergy_nonneg _ _ hh.le m) (legEnergy_comm _ _ _ m)
      (start_meas hf j) (fun w => hf₀ (w 0)) (fun w => hf₁ (w 0)) n a
    have hp' (i : ℕ) : 0 ≤ price L T f i * event L B f (a-((i+1:ℕ):ℝ))
        (times v L T m j (n-(i+1))) := mul_nonneg (price_nn _ _ _ _) (event_nn hf (hk _))
    apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => hp' i)).mp
    rw [ENNReal.ofReal_mul (le_max_right _ _),ENNReal.ofReal_sum_of_nonneg (fun i _ => hp' i)]
    simp_rw [ENNReal.ofReal_mul (price_nn L T f _)]
    rw [show ENNReal.ofReal (max a 0) = ENNReal.ofReal a by simp]
    unfold h at hu
    simp_rw [bead_eq hL hT hf hf₁,event_eq hv.measurable hL hT hf hp] at hu
    exact hu

end Bulk.Shore
