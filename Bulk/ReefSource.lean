module

public import Bulk.ReefMass
public import Bulk.ReefBypass
public import Bulk.CoveChain

/-! # Permutation sum at a specified starting label -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reef
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S U : Finset (Fin n)} {i l : Fin n}

def spokes (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ) (i : Fin n)
    (P Q : Vec Space n) :=
  ∑ π : Perm (Fin n), marked hv hL ht k π i P (Q ∘ π)

lemma spokes_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ) (i : Fin n)
    {Ω : Type} [MeasurableSpace Ω] {P Q : Ω → Vec Space n} (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun w => spokes hv hL ht k i (P w) (Q w) := by
  refine Finset.measurable_sum _ fun π _ => Measurable.const_mul ?_ _
  exact masked_meas hv hL ht _ hP (by fun_prop)

lemma spokes_rel (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (k : ℕ) (i : Fin n)
    (P Q : Vec Space n) (σ : Perm (Fin n)) :
    spokes hv hL ht k i (P ∘ σ) (Q ∘ σ) = spokes hv hL ht k (σ i) P Q := by
  rw [spokes,spokes,← Equiv.sum_comp σ.symm.permCongr]
  refine sum_congr rfl fun π _ => ?_
  have he (l : Fin n) : σ (σ.symm.permCongr π l) = π (σ l) := by simp
  have hq : (Q ∘ σ) ∘ σ.symm.permCongr π = (Q ∘ π) ∘ σ := by funext l; simp [he]
  rw [marked,marked,hq,masked_rel,trail_map σ he,fee_map σ he]

lemma spokes_zero (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (i : Fin n)
    (P Q : Vec Space n) : spokes hv hL ht 0 i P Q = symHeat v L t P Q := by
  simp only [spokes,marked,fee_zero,one_mul,trail_empty,masked_empty,heat_bose]

def source (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n k : ℕ) (p q : Space) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ P, spokes hv hL ht k 0 (put p P) (put q P) ∂Measure.pi fun _ : Fin n => box L

lemma source_zero (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (p q : Space) :
    source hv hL (one_div_pos.mpr hT) n 0 p q = Dens v L T n p q := by
  let ht := one_div_pos.mpr hT
  rw [source,← first_val hv hL hT,total]
  refine congrArg _ (lintegral_congr fun P => ?_)
  rw [spokes_zero,← heat_bose hv hL ht,terms]
  unfold Cove.first
  refine sum_congr rfl fun π _ => congrArg ((Half.heat hv hL ht (n+1)).1 (put p P)) ?_
  funext l;cases l using Fin.cases <;> simp [drop]

end Bulk.Reef
