module

public import Bulk.InwardIntegral

/-! # Integrated loss between two pinned strings -/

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


lemma loss (hv : Measurable v) (g : Guard v C R) (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 ≤ B)
    (hL : 2*√(1+n*duration h j) < L) (hd : 0 < b)
    (hx : b ≤ torusNorm L (x'-x)) (hy : b ≤ torusNorm L (y'-y))
    (hp : Smooth L h B x y μ) (hq : Smooth L h B x' y' ν) [SFinite ν] (l : ℕ) :
    (system hv L hh l n j).contact μ ν ≤
      ENNReal.ofReal (rate C B b (duration h j) (n*duration h j)) := by
  have hd' := duration_pos hh j
  have hk := Packing.K_pos
  have hc := g.pos
  let β := duration h j
  let A := 12*Packing.K/β+64*Packing.K/b^2
  have ha : 0 ≤ A := by unfold A β; positivity
  have hs (u : Fin (j+1)) (i w : Fin n) := ticket_nn hd' (phase_nn hh u) (phase_le hh u) b i w
  have hm (u : Fin (j+1)) :
      (∑ i : Fin n, ∑ w, ∫⁻ P, ∫⁻ Q, potential v L l (P i u) (Q w u) ∂ν ∂μ) ≤
       ENNReal.ofReal (C*B*B * (A*∑ i : Fin n, root (age β (phase h u) i))) := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (ticket_sum hd' (phase_nn hh u) (phase_le hh u) n b) (show 0 ≤ C*B*B by positivity)))
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (by positivity) (sum_nonneg fun w _ => hs u i w))]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (by positivity) (hs u i w))]
    exact sum_le_sum fun w _ => single g hh hb hL hd hx hy hp hq l i w u
  rw [contact_eq _ _ hh]
  refine (mul_le_mul_right (sum_le_sum (fun u _ => hm u)) _).trans ?_
  have hn (u : Fin (j+1)) : 0 ≤ ∑ i : Fin n, root (age β (phase h u) i) :=
    sum_nonneg fun i _ => (root_pos (age_nn hd' (phase_nn hh u) (phase_le hh u) i)).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg (by positivity) (mul_nonneg ha (hn u))),
    ← ENNReal.ofReal_mul hh.le,← Finset.mul_sum,← Finset.mul_sum,
    mul_left_comm h,mul_left_comm h]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (phase_root hh hh' n j) ha) (by positivity))

end Bulk.Inward
