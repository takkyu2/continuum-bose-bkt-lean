module

public import Bulk.ScanMass

/-! # Translation averages of endpoint charges -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

/-- Translation average on a fundamental cube. Both endpoints move together. -/
def Fee.Rate (f : Fee L r) (p : ℝ) :=
  ∀ w a z, ∫⁻ x in cell L, f.cost w (a+x) (z+x) ≤ ENNReal.ofReal p

variable {p q : ℝ} {f g : Fee L r}

lemma Fee.Rate.unit (hf : f.Rate p) (hL : 2 ≤ L) (w : Arm r) (b d : Space) :
    ∫⁻ a in ball b 1, f.cost w a (a+d) ≤ ENNReal.ofReal p := by
  let y := b - (WithLp.toLp 2 fun _ : Fin 3 => (1:ℝ))
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ y]
  refine le_trans ?_ (hf w y (y+d))
  rw [← lintegral_indicator (Unfold.measurableSet_cell _)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases ha : y+x ∈ ball b 1
  · have hx : x ∈ cell L := by
      intro i
      rw [mem_ball,dist_eq_norm] at ha
      have ht := (PiLp.norm_apply_le (y+x-b) i).trans_lt ha
      simp only [y,PiLp.sub_apply,PiLp.add_apply,PiLp.toLp_apply,Real.norm_eq_abs,abs_lt] at ht
      exact ⟨by linarith,by linarith⟩
    rw [indicator_of_mem ha,indicator_of_mem hx,add_right_comm y x d]
  rw [indicator_of_notMem ha]
  exact zero_le

lemma Fee.Rate.small (hf : f.Rate p) (hL : 2 ≤ L) (ht : 0 < δ) : f.Small δ p := by
  intro w b
  have hm : Measurable fun u : Space × Space => kernel δ u.2 * f.cost w u.1 (u.1+u.2) :=
    ((meas_kernel δ).comp measurable_snd).mul
      (f.meas.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.add measurable_snd))))
  have he (a : Space) : (∫⁻ z, kernel δ (z-a) * f.cost w a z) =
      ∫⁻ d, kernel δ d * f.cost w a (a+d) := by
    rw [← lintegral_add_left_eq_self (fun z => kernel δ (z-a) * f.cost w a z) a]
    simp
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ d, kernel δ d * ENNReal.ofReal p := by
      apply lintegral_mono
      intro d
      dsimp only
      rw [lintegral_const_mul' _ _ (show kernel δ d ≠ ∞ from ENNReal.ofReal_ne_top)]
      exact mul_le_mul_right (hf.unit hL w b d) _
    _ = _ := by rw [lintegral_mul_const _ (meas_kernel δ),show ∫⁻ x, kernel δ x = 1 from Unfold.lintegral_heat ht,one_mul]

def Fee.plus (f g : Fee L r) : Fee L r where
  cost w a z := f.cost w a z + g.cost w a z
  meas := f.meas.add g.meas
  per w a z u v := by rw [f.per,g.per]

def Fee.scale (f : Fee L r) (q : ℝ) : Fee L r where
  cost w a z := ENNReal.ofReal q * f.cost w a z
  meas := f.meas.const_mul _
  per w a z u v := by rw [f.per]

lemma Fee.Rate.plus (hf : f.Rate p) (hg : g.Rate q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (f.plus g).Rate (p+q) := by
  intro w a z
  have hm : Measurable fun x => f.cost w (a+x) (z+x) :=
    f.meas.comp (f:=fun x => (w,a+x,z+x)) (by fun_prop)
  simp only [Fee.plus]
  rw [lintegral_add_left hm,ENNReal.ofReal_add hp hq]
  exact add_le_add (hf w a z) (hg w a z)

lemma Fee.Rate.scale (hf : f.Rate p) (hq : 0 ≤ q) : (f.scale q).Rate (q*p) := by
  intro w a z
  simp only [Fee.scale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hq]
  exact mul_le_mul_right (hf w a z) _

end Bulk.Scan
