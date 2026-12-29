module

public import Gas.Bath
public import BoseGas2D.Gas.LoopBoundsHeat

/-! # Jensen estimate over just the common translation of the old paths -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Bath
open Disk

variable {j n k : ℕ} {L ρ h T : ℝ}

abbrev E (ρ L h : ℝ) (m : ℕ) := legEnergy (j := j) (disk ρ) L h m

lemma translate_pair (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h)
    (m : ℕ) (u v : Leg j) :
    (∫⁻ y in cell L, ENNReal.ofReal (E ρ L h m u (fun s => v s + y))) ≤
      ENNReal.ofReal (((j:ℝ)+1) * h * Real.pi / ρ) := by
  let a := ENNReal.ofReal (h * (1/ρ))
  let I (s : Fin (j+1)) := (unitDisk L (u s - v s)).indicator (1 : Plane → ℝ≥0∞)
  have hm (s) : Measurable (I s) := measurable_indicator_unitDisk _ _
  have hp (y : Plane) : ENNReal.ofReal (E ρ L h m u (fun s => v s + y)) ≤ ∑ s, a * I s y := by
    rw [E, legEnergy_comm, legEnergy, ENNReal.ofReal_mul hh.le,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hfin : min (disk ρ (torusNorm L (v s + y - u s))) (m : ℝ≥0∞) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top _))
    rw [ENNReal.ofReal_toReal hfin]
    refine (mul_le_mul_right (min_le_left _ _) _).trans_eq ?_
    dsimp only [a,I,disk]
    rw [ENNReal.ofReal_mul hh.le, show v s + y - u s = y - (u s - v s) by abel]
    by_cases hs : y ∈ unitDisk L (u s - v s)
    · rw [ite_eq_left (show torusNorm L (y - (u s - v s)) ≤ 1 from hs),
        indicator_of_mem hs, Pi.one_apply, mul_one]
    · rw [ite_eq_right (show ¬torusNorm L (y - (u s - v s)) ≤ 1 from hs), indicator_of_notMem hs]
      simp
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_finsetSum _ fun s _ => (hm s).const_mul a]
  refine (Finset.sum_le_sum (g := fun _ => a * ENNReal.ofReal Real.pi) fun s _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ (hm s)]
    exact mul_le_mul_right (lintegral_cell_unitDisk_le hL _) _
  unfold a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

def cross (ρ L h : ℝ) (m : ℕ) (u : Paths j k) (v : Paths j n) :=
  ∑ a, ∑ i, E ρ L h m (u a) (v i)

lemma cross_comp {S : Type*} [MeasurableSpace S] {f : Leg j → Leg j → ℝ}
    (hf : Measurable (Function.uncurry f)) {u v : S → Leg j} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => f (u x) (v x) :=
  hf.comp (hu.prodMk hv)

lemma cross_meas (ρ L h : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (cross (k := k) (n := n) (j := j) ρ L h m)) := by
  change Measurable fun q : Paths j k × Paths j n => ∑ a, ∑ i, E ρ L h m (q.1 a) (q.2 i)
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun i _ => ?_
  exact cross_comp (f := E ρ L h m) (measurable_legEnergy (measurable_disk ρ) L h m j)
    ((measurable_pi_apply a).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

lemma cross_nonneg (ρ L : ℝ) (hh : 0 < h) (m : ℕ) (u : Paths j k) (v : Paths j n) :
    0 ≤ cross ρ L h m u v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      legEnergy_nonneg _ _ hh.le _ _ _

lemma cross_period (ρ L h : ℝ) (m : ℕ) (u : Paths j k) (v : Paths j n) (r : Fin n → Fin 2 → ℤ) :
    cross ρ L h m u (shift v (period L ∘ r)) = cross ρ L h m u v := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  exact (legEnergy_comm _ _ _ _ _ _).trans
    ((energy_period ρ L h m (v i) (u a) (r i)).trans (legEnergy_comm _ _ _ _ _ _))

theorem cross_bound (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h)
    (hn : (n:ℝ) ≤ 2 * ρ * L^2) (m : ℕ) (u : Paths j k) (v : Paths j n) :
    (∫⁻ y in cell L, ENNReal.ofReal (cross ρ L h m u (shift v (fun _ => y)))) ≤
      ENNReal.ofReal (L^2) * ENNReal.ofReal ((k:ℝ) * (2 * Real.pi * ((j:ℝ)+1) * h)) := by
  have hm (a : Fin k) (i : Fin n) :
      Measurable fun y => ENNReal.ofReal (E ρ L h m (u a) (fun s => v i s + y)) :=
    ((measurable_legEnergy (measurable_disk ρ) L h m j).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun _ => measurable_const.add measurable_id))).ennreal_ofReal
  have he (y : Plane) : ENNReal.ofReal (cross ρ L h m u (shift v (fun _ => y))) =
      ∑ a, ∑ i, ENNReal.ofReal (E ρ L h m (u a) (fun s => v i s + y)) := by
    rw [cross, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      legEnergy_nonneg _ _ hh.le _ _ _)]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => legEnergy_nonneg _ _ hh.le _ _ _)
  simp_rw [he]
  erw [lintegral_finsetSum _ fun a _ => Finset.measurable_fun_sum _ fun i _ => hm a i]
  refine (Finset.sum_le_sum (g := fun _ => ∑ _i : Fin n,
    ENNReal.ofReal (((j:ℝ)+1) * h * Real.pi / ρ)) fun a _ => ?_).trans ?_
  · erw [lintegral_finsetSum _ fun i _ => hm a i]
    exact Finset.sum_le_sum fun i _ => translate_pair hρ hL hh m (u a) (v i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn
    (by positivity : 0 ≤ ((j:ℝ)+1) * h * Real.pi / ρ)) (Nat.cast_nonneg k)).trans_eq (by field_simp)

end BoseGas2D.Gas.Bath
