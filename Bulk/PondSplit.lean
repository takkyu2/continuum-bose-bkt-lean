module

public import Bulk.PondDen

/-! # Removing one row without factorizing the position weight -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pond
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
open Current
variable {G J : Law n} {α β γ R E : ℝ≥0∞} {A x r₀ : ℝ} {X Y : Space}

lemma split_row (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (P : Vec Space n)
    (p q : Space) :
    symHeat v L t (put p P) (put q P) ≤
      hop L t p q * symHeat v L t P P + ∑ i, Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q i P := by
  have hb := Lagoon.next_bound hv hL ht 0 (fun _ => 1) 0 P p q
  simp only [zero_add,one_mul] at hb
  refine le_trans ?_ hb
  rw [← heat_bose hv hL ht,wheel]
  refine sum_le_sum fun π _ => ?_
  have hf : fullTrail π (0+1) 0 := by simp [fullTrail,trail]
  simp only [prize,Lagoon.price,if_pos hf,one_mul]
  exact masked_ge hv hL ht _ _ _

lemma one_exit (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) {G : Law (n+1)}
    (hG : Measurable G) (hs : Symm G) (p q : Space) (i : Fin (n+1)) :
    (∫⁻ P, G P * Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q i P ∂Measure.pi fun _ => box L) =
    ∫⁻ y in cell L, hop L t p y * ∫⁻ X : Vec Space n, G (put y X) *
      symHeat v L t (put y X) (put q X) ∂Measure.pi fun _ => box L := by
  rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  have he (P : Vec Space (n+1)) :
      Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q i (P ∘ swap 0 i) =
      Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q 0 P := by
    rw [Lagoon.outward,Lagoon.outward,Cove.change,wheel_rel,Function.comp_apply,swap_apply_right]
  simp_rw [hs _ _,he]
  have hm : Measurable (fun P => G P * Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q 0 P) := hG.mul (Lagoon.outward_meas hv hL ht 0
    (F:=fun _ => 1) measurable_const 0 p q 0)
  rw [Unfold.lintegral_pi_cons _ hm]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul' _ _ (show hop L t p y ≠ ∞ from pheat_ne_top hL ht _)]
  refine lintegral_congr fun X => ?_
  have he' : Function.update (put y X) 0 q = put q X := by
    funext l; cases l using Fin.cases <;> simp
  change G (put y X) * Lagoon.outward _ _ _ _ _ _ _ _ 0 (put y X) = _
  rw [Lagoon.outward,put_zero,he',wheel_zero,one_mul,mul_left_comm]

lemma exits (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) {G : Law (n+1)}
    (hG : Measurable G) (hs : Symm G) (p q : Space) :
    mean L (fun P => G P * ∑ i, Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q i P) =
      ∫⁻ y in cell L, hop L t p y * openEnd v L t (fun X : Vec Space n => G (put y X)) y q := by
  simp only [mean,mul_sum]
  have hm (i) : Measurable (fun P => G P * Lagoon.outward hv hL ht 0 (fun _ => 1) 0 p q i P) := hG.mul (Lagoon.outward_meas hv hL ht 0
    (F:=fun _ => 1) measurable_const 0 p q i)
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  simp_rw [one_exit hv hL ht hG hs]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Reef.factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]
  refine lintegral_congr fun y => ?_
  rw [mul_left_comm]; rfl

end Bulk.Pond
