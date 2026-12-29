module

public import Bulk.LagoonWheel

/-! # A bounded weight at a single phase of the canonical trace -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Lagoon
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}

def factors (W : Space → ℝ≥0∞) (P : Vec Space n) := ∏ i, W (P i)

lemma factors_meas (hW : Measurable W) :
    Measurable (factors W (n:=n)) :=
  Finset.measurable_prod _ fun i _ => hW.comp (measurable_pi_apply i)

lemma factors_put (W : Space → ℝ≥0∞) (p : Space) (P : Vec Space n) :
    factors W (put p P) = W p * factors W P := by
  simp [factors,Fin.prod_univ_succ]

lemma factors_perm (W : Space → ℝ≥0∞) (P : Vec Space n) (σ : Perm (Fin n)) :
    factors W (P ∘ σ) = factors W P := Equiv.prod_comp σ (fun i => W (P i))

def total (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ P, factors W P * symHeat v L t P P ∂Measure.pi fun _ : Fin n => box L

def den (v : Space → ℝ≥0∞) (L t : ℝ) (W : Space → ℝ≥0∞) (n : ℕ) (p q : Space) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ P, factors W P * symHeat v L t (put p P) (put q P)
    ∂Measure.pi fun _ : Fin n => box L

def chain (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (W : Space → ℝ≥0∞)
    (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (n k : ℕ) (p q : Space) :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ P, factors W P * wheel hv hL ht B F k 0 (put p P) (put q P)
    ∂Measure.pi fun _ : Fin n => box L

@[fun_prop] lemma phys_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    {Ω : Type} [MeasurableSpace Ω] {X Y : Ω → Vec Space n} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun w => symHeat v L t (X w) (Y w) := by
  have h := (measurable_symHeat (n:=n) hv hL ht).comp (hX.prodMk hY)
  simpa only [Function.comp_def, Function.uncurry] using h

lemma chain_nil (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (B : ℝ≥0∞) (F : Space → ℝ≥0∞) (n : ℕ) (p q : Space) :
    chain hv hL ht W B F n 0 p q = F p * den v L t W n p q := by
  have hm : Measurable fun P : Vec Space n => factors W P * symHeat v L t (put p P) (put q P) :=
    by
      refine Measurable.mul (factors_meas hW) ?_
      exact phys_meas hv hL ht (X:=fun P : Vec Space n => put p P) (Y:=fun P => put q P)
        (put_meas measurable_const measurable_id) (put_meas measurable_const measurable_id)
  unfold chain den
  rw [mul_left_comm (F p),← lintegral_const_mul _ hm]
  refine congrArg _ (lintegral_congr fun P => ?_)
  rw [wheel_zero,put_zero,mul_left_comm]

end Bulk.Lagoon
