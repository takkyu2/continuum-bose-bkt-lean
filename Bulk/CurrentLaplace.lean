module

public import Bulk.CurrentMax
public import Bulk.CurrentPrior

/-! # Cancellation of the constant chemical tilt in the exponential moment -/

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
variable {f : Space → ℝ} {ν : Measure Space} [IsFiniteMeasure ν] {x α β γ r₀ : ℝ}

def laplace (v : Space → ℝ≥0∞) (L T a : ℝ) (f : Space → ℝ) (n : ℕ) :=
  mean L fun P : Vec Space n => ENNReal.ofReal (Real.exp (a*∑ i, f (P i))) *
    symHeat v L (1/T) P P

lemma cancel_tilt (v : Space → ℝ≥0∞) (L T x a : ℝ) (f : Space → ℝ) (n : ℕ) :
    total v L (1/T) (tilt x a f) n = ENNReal.ofReal (Real.exp (n*x))*laplace v L T a f n := by
  unfold laplace mean Lagoon.total
  rw [mul_left_comm _ ((n ! : ℝ≥0∞)⁻¹),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (lintegral_congr fun P => ?_)
  rw [factors_tilt,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]

lemma mgf (h : Plan hv hL (one_div_pos.mpr hT) s ε k u H
    (ENNReal.ofReal (Real.exp (x+α))) B (ENNReal.ofReal r₀))
    (hr : 0 ≤ r₀) (hx : 0 ≤ x) (ha : 0 < α) (hf : Measurable f)
    (h₀ : ∀ p, 0 ≤ f p) (h₁ : ∀ p, f p ≤ 1)
    (hd : ∀ p, ENNReal.ofReal (f p) ≤ ∫⁻ z, disk L s z p ∂ν)
    (hj : ∀ j < n, Shore.den v L T j / Shore.den v L T (j+1) ≤ Real.exp x) :
    laplace v L T α f n ≤ ENNReal.ofReal (Real.exp (2*(α*((ν Set.univ).toReal*r₀))))*
      Surf.Z v L T n := by
  let P := fun a V => ∀ j ≤ n, total v L (1/T) (tilt x a f) j ≤ V
  have hh := discretize ha (show 0 ≤ (ν Set.univ).toReal*r₀ by positivity) _
    P (base_max hv hL hT hj f) (fun a b hb hab ha' hs V hV => by
      refine one_step (hT:=hT) h hr hx hf h₀ hd hb hab ?_ hs hV
      intro p
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (add_le_add le_rfl ((mul_le_of_le_one_right (hb.trans hab) (h₁ p)).trans ha'))))
  have ht := hh n le_rfl
  rw [cancel_tilt,mul_left_comm (ENNReal.ofReal (Real.exp (2*_)))] at ht
  exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp ht

end Bulk.Current
