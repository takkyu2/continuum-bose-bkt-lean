module

public import Bulk.BrookRatio
public import Bulk.ArcRow
public import Bulk.CoveRate

/-! # Summability of the short arc and a volume cost on the long arc -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Brook
open MeasureTheory Metric Chessboard RareArms Cove LoopBounds Filter Topology
open scoped ENNReal Nat
variable {μ : Measure Space} [SigmaFinite μ] {A : Ker μ} {x y z o : Space}
    {s t h L T d a b c ε : ℝ} {k j i n m p q r l : ℕ} {U V B : ℝ≥0∞}
    {v : Space → ℝ≥0∞}

def tariff (s T : ℝ) (v : Space → ℝ≥0∞) (a b : Fin k) :=
  G^4 * (((√T)^3*(vacuum (b-a).val + vacuum (a-b).val) + heat s 0) * strength v)

def bill (s T : ℝ) (v : Space → ℝ≥0∞) (k : ℕ) :=
  G^4 * (((√T)^3*(critical + critical) + k*heat s 0) * strength v)

lemma tariff_nn (hs : 0 < s) (v : Space → ℝ≥0∞) (a b : Fin k) :
    0 ≤ tariff s T v a b := by
  have := G_pos
  have := strength_nn v
  have := peak_pos hs
  have := Arc.vac_nn (a-b).val
  have := Arc.vac_nn (b-a).val
  unfold tariff;positivity

lemma bill_nn (hs : 0 < s) (v : Space → ℝ≥0∞) (k : ℕ) :
    0 ≤ bill s T v k := by
  have := G_pos
  have := strength_nn v
  have := peak_pos hs
  have := critical_pos
  unfold bill;positivity

lemma tariff_comm (s T : ℝ) (v : Space → ℝ≥0∞) (a b : Fin k) :
    tariff s T v a b = tariff s T v b a := by unfold tariff;rw [add_comm (vacuum _)]

lemma row (v : Space → ℝ≥0∞) (a : Fin k) (s T : ℝ) :
    ∑ b, tariff s T v a b ≤ bill s T v k := by
  letI : NeZero k := ⟨by have := a.isLt;omega⟩
  have h₁ : ∑ b : Fin k, vacuum (a-b).val = ∑ b : Fin k, vacuum b.val :=
    Equiv.sum_comp (Equiv.subLeft a) fun z => vacuum z.val
  have h₂ : ∑ b : Fin k, vacuum (b-a).val = ∑ b : Fin k, vacuum b.val :=
    Equiv.sum_comp (Equiv.subRight a) fun z => vacuum z.val
  unfold tariff bill
  rw [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    h₁,h₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have := strength_nn v
  have := Arc.total_vac k
  gcongr

lemma cut_time (hT : 0 < T) (ht : 2*(r:ℝ)*h = 1/T) (hn : 0 < n) :
    heat (2*((n*r:ℕ):ℝ)*h) 0 = (√T)^3 * vacuum n := by
  rw [Nat.cast_mul,show 2*((n:ℝ)*r)*h = n*(1/T) by rw [← ht];ring,heat_units hT
    (by positivity),Normal.thermal_eq hT,smul_zero,heat_zero,vacuum]

end Bulk.Brook
