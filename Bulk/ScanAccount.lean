module

public import Bulk.ScanCharge
public import Bulk.ScanGuard
public import Bulk.ScanPool

/-! # Joint test of the actual bridge and two sets of possible bridges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

variable {ζ D ν : ℝ}

def group (f : Fee L r) (D : ℝ) := f.plus ((f.first D).plus (f.second D))

def account (f : Fee L r) (ζ D ν : ℝ) :=
  ((guard L ζ r).scale 2).plus ((group f D).scale (64/ν))

def price (ζ D ν t : ℝ) := 256*ζ^3 + 64/ν*(t*(1 + 2*Spread.vol D))

lemma account_rate (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (m j : ℕ)
    (hz : 0 < ζ) (D : ℝ) (hn : 0 < ν) :
    (account (charge hv L hh m j) ζ D ν).Rate
      (price ζ D ν (((j+1:ℝ)*h)*strength v)) := by
  have he := charge_rate hv hL hh m j
  have ht : 0 ≤ (j+1:ℝ)*h*strength v := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hD := volume_pos' D
  have hb := he.plus ((he.first (D:=D) ht).plus (he.second (D:=D) ht)
    (by positivity) (by positivity)) ht (by positivity)
  unfold price account group
  convert ((guard_rate (r:=j+1) hL hz).scale (by norm_num : 0 ≤ (2:ℝ))).plus
    (hb.scale (by positivity : 0 ≤ 64/ν)) (by positivity) (by positivity) using 1
  ring

def sumCost (f : Fee L r) (W : Fin n → Arm r) (O : Finset (Fin n)) (a z : Space) :=
  ∑ l ∈ O, f.cost (W l) a z

variable {f : Fee L r} {W : Fin n → Arm r} {O : Finset (Fin n)} {a z : Space}

lemma check_guard (hf : sumCost (account f ζ D ν) W O a z < 2) {l : Fin n} (hl : l ∈ O) :
    ζ < torusNorm L (a-W l 0) ∧ ζ < torusNorm L (z-W l (Fin.last r)) := by
  have h1 := (Finset.single_le_sum (f:=fun l => (account f ζ D ν).cost (W l) a z)
    (fun _ _ => zero_le) hl).trans_lt hf
  have h2 : ENNReal.ofReal 2 * (near L ζ (a-W l 0) + near L ζ (z-W l (Fin.last r))) < 2 :=
    lt_of_le_of_lt le_self_add h1
  constructor <;> by_contra! he
  · simp only [near,if_pos he] at h2
    apply h2.not_ge
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact le_mul_of_one_le_right' le_self_add
  · simp only [near,if_pos he] at h2
    apply h2.not_ge
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact le_mul_of_one_le_right' le_add_self

lemma check_cost (hf : sumCost (account f ζ D ν) W O a z < 2) (hn : 0 < ν) :
    sumCost f W O a z ≤ ENNReal.ofReal (ν/32) ∧
    sumCost (f.first D) W O a z ≤ ENNReal.ofReal (ν/32) ∧
    sumCost (f.second D) W O a z ≤ ENNReal.ofReal (ν/32) := by
  simp only [sumCost,account,group,Fee.plus,Fee.scale,Finset.sum_add_distrib,← Finset.mul_sum] at hf
  let e := ENNReal.ofReal (64/ν)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (by positivity)
  have ht : e ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 : e * (sumCost f W O a z + (sumCost (f.first D) W O a z +
      sumCost (f.second D) W O a z)) < 2 := lt_of_le_of_lt le_add_self hf
  have h2 : (2:ℝ≥0∞) = e * ENNReal.ofReal (ν/32) := by
    unfold e
    rw [← ENNReal.ofReal_mul (by positivity),show 64/ν*(ν/32) = 2 by field_simp; ring]
    norm_num
  rw [h2] at h1
  have h3 := (ENNReal.mul_le_mul_iff_right he.ne' ht).mp h1.le
  exact ⟨le_trans le_self_add h3,le_trans (le_trans le_self_add le_add_self) h3,
    le_trans (le_trans le_add_self le_add_self) h3⟩

end Bulk.Scan
