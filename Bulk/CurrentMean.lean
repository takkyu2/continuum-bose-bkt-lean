module

public import Bulk.LagoonTrace

/-! # Linearity of the factorial-normalized position integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Current
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}

abbrev Law (n : ℕ) := Vec Space n → ℝ≥0∞
variable {f g' : Law n}

lemma mean_add (L : ℝ) (hf : Measurable f) (g : Law n) :
    mean L (fun X => f X + g X) = mean L f + mean L g := by
  rw [mean,lintegral_add_left hf,mul_add];rfl

lemma mean_const (L : ℝ) (c : ℝ≥0∞) (hf : Measurable f) :
    mean L (fun X => c * f X) = c * mean L f := by
  rw [mean,lintegral_const_mul c hf,mul_left_comm];rfl

lemma mean_sum (L : ℝ) (I : Finset ℕ) {G : ℕ → Law n} (hG : ∀ i, Measurable (G i)) :
    mean L (fun X => ∑ i ∈ I, G i X) = ∑ i ∈ I, mean L (G i) := by
  rw [mean,lintegral_finsetSum _ (fun i _ => hG i),mul_sum];rfl

def weight (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (P : Vec Space n) :=
  factors W P * symHeat v L t P P

lemma weight_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hW : Measurable W) (n : ℕ) : Measurable (weight (n:=n) v L t W) := by
  refine Measurable.mul (factors_meas hW) ?_
  exact phys_meas hv hL ht (n:=n) measurable_id measurable_id

lemma mean_weight (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) :
    mean L (weight (n:=n) v L t W) = total v L t W n := rfl

lemma linear (L : ℝ) {X Y Z : Law n} {G : ℕ → Law n} (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) (hG : ∀ i, Measurable (G i))
    (I : Finset ℕ) (A B C D : ℝ≥0∞)
    (h : ∀ P, A * X P ≤ B * Y P + (C * Z P + D * ∑ i ∈ I, G i P)) :
    A * mean L X ≤ B * mean L Y + (C * mean L Z + D * ∑ i ∈ I, mean L (G i)) := by
  rw [← mean_sum L I hG,← mean_const L A hX,← mean_const L B hY,← mean_const L C hZ,
    ← mean_const L D (Finset.measurable_sum I (fun i _ => hG i)),← mean_add L (hZ.const_mul C),
    ← mean_add L (hY.const_mul B)]
  exact mul_le_mul_right (lintegral_mono h) _

end Bulk.Current
