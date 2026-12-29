module

public import Bulk.InwardPhase
public import Bulk.InwardTicket
public import Bulk.HavenExpand
public import Bulk.LockPhysical

/-! # Pair energy of distinct strings at common phases -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Bay Haven
variable {μ ν : Measure (Paths n j)} {x' y' : Space} {P Q : Paths n j}


def cross (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (P Q : Paths n j) :=
  ∑ i, ∑ w, legEnergy v L h l (P i) (Q w)

def system (hv : Measurable v) (L : ℝ) (hh : 0 < h) (l n j : ℕ) : Haven.Energy (Paths n j) where
  f := cross v L h l
  symm := fun P Q => by
    unfold cross
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => legEnergy_comm _ _ _ _ _ _
  nn := fun P Q => sum_nonneg fun _ _ => sum_nonneg fun _ _ => legEnergy_nonneg _ _ hh.le _ _ _
  meas := by
    unfold Function.uncurry cross
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun w _ =>
      Anchor.apply₂ (measurable_legEnergy hv L h l j) (by fun_prop) (by fun_prop)

def rate (C B b β t : ℝ) :=
  C*B*B * ((12*Packing.K/β+64*Packing.K/b^2) * (4*√t))

def Smooth (L h B : ℝ) (x y : Space) (μ : Measure (Paths n j)) :=
  ∀ (i : Fin n) (u : Fin (j+1)), Blur L (age (duration h j) (phase h u) i) B
    (source (duration h j) (phase h u) i x y) μ (fun W => W i u)

lemma single (g : Guard v C R) (hh : 0 < h) (hb : 0 ≤ B)
    (hL : 2*√(1+n*duration h j) < L) (hd : 0 < b)
    (hx : b ≤ torusNorm L (x'-x)) (hy : b ≤ torusNorm L (y'-y))
    (hp : Smooth L h B x y μ) (hq : Smooth L h B x' y' ν)
    (l : ℕ) (i w : Fin n) (u : Fin (j+1)) :
    (∫⁻ P, ∫⁻ Q, potential v L l (P i u) (Q w u) ∂ν ∂μ) ≤
      ENNReal.ofReal (C*B*B * ticket (duration h j) (phase h u) b i w) := by
  have hd' := duration_pos hh j
  have he := phase_nn hh u
  have hf := phase_le hh u
  have ht := (hp i u).contact (hq w u) (age_nn hd' he hf w) hb g l
  rw [ENNReal.ofReal_mul (by have := g.pos;positivity)]
  exact ht.trans (mul_le_mul_right (ticket_bound hd' he hf hL hd hx hy i w) _)

end Bulk.Inward
