module

public import Bulk.LagoonWeight

/-! # Measurability and the diagonal bound at the open end -/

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

@[fun_prop] lemma den_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (n : ℕ) {Ω : Type} [MeasurableSpace Ω] {p q : Ω → Space} (hp : Measurable p)
    (hq : Measurable q) : Measurable fun z => den v L t W n (p z) (q z) := by
  unfold den
  refine Measurable.const_mul ?_ _
  apply Measurable.lintegral_prod_right
  refine Measurable.mul ((factors_meas hW).comp measurable_snd) ?_
  exact phys_meas hv hL ht
    (X:=fun z : Ω × Vec Space n => put (p z.1) z.2) (Y:=fun z => put (q z.1) z.2)
    (by fun_prop) (by fun_prop)

lemma den_am (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hW : Measurable W)
    (n : ℕ) (p q : Space) :
    den v L t W n p q ≤ den v L t W n p p + den v L t W n q q := by
  have hm : Measurable fun P : Vec Space n => factors W P * symHeat v L t (put p P) (put p P) :=
    by
      refine Measurable.mul (factors_meas hW) ?_
      exact phys_meas hv hL ht
         (X:=fun P : Vec Space n => put p P) (Y:=fun P => put p P) (by fun_prop) (by fun_prop)
  unfold den
  rw [← mul_add,← lintegral_add_left hm]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  rw [← mul_add]
  refine mul_le_mul_right (le_trans ?_ (symHeat_am hv hL ht _ _)) _
  rw [two_mul];exact le_add_right le_rfl

end Bulk.Lagoon
