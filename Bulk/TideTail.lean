module

public import Bulk.TidePay

/-! # An explicit three-term estimate for insufficient separated labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Tide
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Filter Topology Lagoon Current Pond Cane Rush Reed Basin Marsh Shoal Fen
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε R A K H B η δ θ x u M D C : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {q p o y : Space} {O : Fin m → Space}
    {f : Space → ℝ} {π : Perm (Fin n)} {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}

lemma three (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Separated L R O) (hR : 0 < R) (hb : b ≤ 2*R) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : laplace v L T (-a) (zone L R O) n ≤ fac (-(a*(4*x))) * Surf.Z v L T n)
    (hp : moment v L T c (shortage L R b O) n ≤ fac (c*(x/2)) * Surf.Z v L T n)
    (hs : Shore.num v L T k (zone L R O) n x / Shore.den v L T n ≤ Real.exp (-(c*x))) :
    trace hv hL hT (miss (n:=n) L R b x O k) ≤
      (fac (-(a*x)) + (fac (-(c*(x/2))) + fac (-(c*x)))) * Surf.Z v L T n := by
  have hm := Dune.wells_meas L (2*R) O
  have hu : Measurable (fun P : Vec Space n => fac (-a * ∑ i, zone L R O (P i))) := by
    unfold fac zone;fun_prop
  have hw : Measurable (shortage L R b O n) :=
    (pop_meas _ _ _ _).sub (Finset.measurable_sum _ (fun _ _ => rank_meas _ _ _ _ _))
  have hv' : Measurable (fun P : Vec Space n => fac (c * shortage L R b O n P)) := by
    unfold fac;fun_prop
  refine le_trans (pay_both hv hL hT hu hv' (by_cases_cost h hR hb ha hc)) ?_
  rw [short_total hv hL hT hm,add_mul,add_mul]
  rw [moment_eq'] at hp
  refine add_le_add ((mul_le_mul_right hl _).trans_eq ?_)
    (add_le_add ((mul_le_mul_right hp _).trans_eq ?_) ?_)
  · rw [← mul_assoc,fac_mul,show a*(3*x) + -(a*(4*x)) = -(a*x) by ring]
  · rw [← mul_assoc,fac_mul,show -(c*x)+c*(x/2) = -(c*(x/2)) by ring]
  have he := ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Tag.partition_pos hv hL hT n)).mp hs)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at he
  exact he

end Bulk.Tide
