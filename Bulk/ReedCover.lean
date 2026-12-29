module

public import Bulk.ReedTangent

/-! # Control of the outer count under the nonlinear tilt -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reed
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C x y z M A R : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}
    {U V B K α β H : ℝ≥0∞}
variable {Y : Score} {psi : Space → ℝ}

lemma dominates (h : Screen L t f g near witness B H)
    (hy : Fits Y f witness) (hpsi : ∀ p, g p = ENNReal.ofReal (psi p))
    (hp : ∀ p, 0 ≤ psi p) (P : Vec Space n) : Y n P ≤ ∑ i, psi (P i) := by
  cases n with
  | zero =>
    simpa using hy.size P
  | succ n =>
    apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => hp (P i))).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp _)]
    refine (hy.roots P).trans (sum_le_sum fun i _ => ?_)
    rw [← hpsi,tests]
    exact ((mul_le_mul_right ((h.hit (P i)).bound _) _).trans_eq (mul_one _)).trans (h.cover _)

lemma average (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Screen L t f g near witness B H) (hy : Fits Y f witness)
    (hpsi : ∀ p, g p = ENNReal.ofReal (psi p)) (hp : ∀ p, 0 ≤ psi p) (hm : Measurable psi)
    (ha : 0 < a) (hx : a ≤ x) (hM : 0 ≤ M)
    (hz : laplace v L T (2*a) psi n ≤ fac (2*a*M)*Surf.Z v L T n) :
    mean L (fun P => probe g P * pay v L (1/T) (shift x a Y n) P) ≤
      ENNReal.ofReal (2*M)*mass v L (1/T) (shift x a Y n) := by
  let G := fun P : Vec Space n => ∑ i, psi (P i)
  let J := fun P : Vec Space n => fac (n*x + 2*a*G P - 2*a*M) * symHeat v L (1/T) P P
  have hg : Measurable G := by unfold G;fun_prop
  have hj : Measurable J := by
    refine Measurable.mul ?_ (phys_meas hv hL (one_div_pos.mpr hT) measurable_id measurable_id)
    unfold fac;fun_prop
  have h₀ : mean L J ≤ fac (n*x)*Surf.Z v L T n := by
    refine le_trans ?_ (le_trans (mul_le_mul_right hz (fac (n*x-2*a*M))) (le_of_eq ?_))
    · unfold laplace mean
      rw [mul_left_comm (fac _),← lintegral_const_mul' _ _ (fac_fin _)]
      refine mul_le_mul_right (lintegral_mono fun P => le_of_eq ?_) _
      change fac (n*x + 2*a*G P - 2*a*M) * _ = fac (n*x-2*a*M) * (fac (2*a*G P) * _)
      rw [← mul_assoc,fac_mul]; congr 2; ring
    rw [← mul_assoc,fac_mul,sub_add_cancel]
  have hw := pay_meas hv hL (one_div_pos.mpr hT) ((shift_reg hy ha.le hx).meas n)
  have he : ∀ P : Vec Space n, probe g P = ENNReal.ofReal (G P) := by
    intro P
    simp only [probe,G,hpsi,ENNReal.ofReal_sum_of_nonneg (fun i _ => hp (P i))]
  simp_rw [he]
  refine upper ha hg (fun P => sum_nonneg fun i _ => hp _) (by positivity) hw hj ?_
    (shift_fin hv hL hT hy ha.le x n) (h₀.trans (shift_base hv hL hT hy ha.le x n))
  intro P
  unfold J Pond.pay shift
  rw [← mul_assoc,fac_mul]
  refine mul_le_mul_left (fac_le.mpr ?_) _
  have hh : Y n P ≤ G P := dominates h hy hpsi hp _
  nlinarith

end Bulk.Reed
