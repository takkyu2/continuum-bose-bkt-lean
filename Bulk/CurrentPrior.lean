module

public import Bulk.CurrentTilt
public import Bulk.ReefTrace
public import Bulk.ShoreThermal

/-! # The unperturbed maximum occurs at the requested particle number -/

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

lemma base_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (x : ℝ) (f : Space → ℝ) (n : ℕ) :
    total v L (1/T) (tilt x 0 f) n =
      ENNReal.ofReal (Real.exp (n*x)) * Surf.Z v L T n := by
  simp only [Lagoon.total,factors_tilt,zero_mul,add_zero]
  exact stop_branch hv hL hT _ _

lemma base_max (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hj : ∀ j < n, Shore.den v L T j / Shore.den v L T (j+1) ≤ Real.exp x)
    (f : Space → ℝ) (j : ℕ) (h : j ≤ n) :
    total v L (1/T) (tilt x 0 f) j ≤
      ENNReal.ofReal (Real.exp (n*x)) * Surf.Z v L T n := by
  rw [base_eq hv hL hT]
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine (ih (fun i hi => hj i (by omega))).trans ?_
    have hp : 0 < Shore.den v L T (n+1) := Tag.partition_pos hv hL hT _
    have he : Surf.Z v L T n ≤ ENNReal.ofReal (Real.exp x) * Surf.Z v L T (n+1) := by
      rw [Surf.Z,Surf.Z,← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mp (hj n (by omega)))
    refine (mul_le_mul_right he _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
      Nat.cast_succ,add_mul,one_mul]

end Bulk.Current
