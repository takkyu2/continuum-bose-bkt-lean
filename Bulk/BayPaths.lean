module

public import Bulk.BayReach
public import Bulk.CutPath

/-! # Factoring the path weight at one distinguished label -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}
open Cut
variable {J : ℕ}

abbrev Paths (n j : ℕ) := Vec (Fin (j+1) → Space) n

def atTime (W : Paths n j) (r : Fin (j+1)) : Vec Space n := fun i => W i r

lemma time_meas (n : ℕ) (r : Fin (j+1)) : Measurable (fun W : Paths n j => atTime W r) := by
  unfold atTime; fun_prop

lemma time_put (W : Paths n j) (w : Fin (j+1) → Space) (r : Fin (j+1)) :
    atTime (put w W) r = put (w r) (atTime W r) := by
  funext i; cases i using Fin.cases <;> simp [atTime]

def load (L : ℝ) (k : ℕ) (I : Finset (Fin j)) (i : Fin n) (W : Paths n j) :=
  ∑ r ∈ I, flag L k i (atTime W r.succ)

lemma load_meas (L : ℝ) (k : ℕ) (I : Finset (Fin j)) (i : Fin n) :
    Measurable (load L k I i) :=
  Finset.measurable_sum _ fun r _ => (flag_meas L k i).comp (time_meas _ r.succ)

def shadow (L : ℝ) (k : ℕ) (W : Paths n j) : Tests j :=
  fun r y => flag L k 0 (put y (atTime W r.succ))

lemma load_put (L : ℝ) (k : ℕ) (I : Finset (Fin j)) (W : Paths n j)
    (w : Fin (j+1) → Space) :
    load L k I 0 (put w W) = gate I (shadow L k W) w := by
  simp only [load,gate,shadow,time_put]

def keep (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (W : Paths n j)
    (w : Fin (j+1) → Space) :=
  ENNReal.ofReal (Real.exp (-h * ∑ r, field v L m (put (w r) (atTime W r)) 0))

lemma keep_meas (hv : IsRepulsive v) (L h : ℝ) (m : ℕ) (W : Paths n j) :
    Measurable (keep v L h m W) := by
  unfold keep
  apply Measurable.ennreal_ofReal
  apply Real.measurable_exp.comp
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun r _ =>
    (field_meas hv L m 0).comp (put_meas (measurable_pi_apply r) measurable_const)

lemma keep_split (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (W : Paths n j)
    (w : Fin (j+1) → Space) (q : Space) (Q : Vec Space n) :
    pathWeight (energy v L m) h (put w W) (put q Q) =
      pathWeight (energy v L m) h W Q *
        (legKernel (Bulk.heat h) w (fun _ => q) * keep v L h m W w) := by
  have hr (r : Fin (j+1)) :
      energy v L m (fun i => put w W i r) =
        field v L m (put (w r) (atTime W r)) 0 + energy v L m (fun i => W i r) := by
    change energy v L m (atTime (put w W) r) = _
    rw [time_put,energy_split,drop_put]
    rfl
  unfold pathWeight keep
  rw [Fin.prod_univ_succ]
  simp only [put_zero,put_succ,hr,sum_add_distrib,mul_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end Bulk.Bay
