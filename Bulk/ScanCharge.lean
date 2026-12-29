module

public import Bulk.ScanEnergy

/-! # Expected energy under a bridge, with no bound on the height -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

open Unfold Survive

def mean (v : Space → ℝ≥0∞) (L h : ℝ) (m : ℕ) (c : Arm j) (a z : Space) :=
  armIntegral h a z (fun w => energyLoad v L h m w c) *
    (kernel ((j+1:ℝ)*h) (z-a))⁻¹

lemma meas_mean {Ω : Type*} [MeasurableSpace Ω] (hv : Measurable v) (L h : ℝ) (m : ℕ)
    {c : Ω → Arm j} {a z : Ω → Space} (hc : Measurable c)
    (ha : Measurable a) (hz : Measurable z) :
    Measurable fun x => mean v L h m (c x) (a x) (z x) := by
  refine Measurable.mul ?_ (by fun_prop)
  have he (x : Ω) : armIntegral h (a x) (z x) (fun w => energyLoad v L h m w (c x)) =
      ∫⁻ Q : Fin j → Space, legKernel (heat h) (Fin.cons (a x) Q) (fun _ => z x) *
        energyLoad v L h m (Fin.cons (a x) Q) (c x) :=
    armIntegral_eq h _ _ (measurable_energyLoad (w:=id) (c:=fun _ => c x)
      hv L h m measurable_id measurable_const)
  simp_rw [he]
  have hw : Measurable fun p : Ω × (Fin j → Space) => (Fin.cons (a p.1) p.2 : Arm j) :=
    measurable_cons (ha.comp measurable_fst) measurable_snd
  exact Measurable.lintegral_prod_right' (f := fun p : Ω × (Fin j → Space) =>
    legKernel (heat h) (Fin.cons (a p.1) p.2) (fun _ => z p.1) *
      energyLoad v L h m (Fin.cons (a p.1) p.2) (c p.1))
    ((measurable_legKernel_heat h hw (measurable_pi_iff.2 fun _ => hz.comp measurable_fst)).mul
      (measurable_energyLoad hv L h m hw (hc.comp measurable_fst)))

def init (w : Arm (j+1)) : Arm j := fun i => w i.castSucc

def charge (hv : IsRepulsive v) (L : ℝ) (hh : 0 < h) (m j : ℕ) : Fee L (j+1) where
  cost w := mean v L h m (init w)
  meas := meas_mean hv.measurable L h m (by unfold init; fun_prop) (by fun_prop) (by fun_prop)
  per w a z u u' := by
    unfold mean
    rw [add_sub_add_right_eq_sub,shift_arm hh _ _ _ (measurable_energyLoad
      (w:=fun x : Arm j => x) (c:=fun _ => init fun i => w i+period L u)
      hv.measurable L h m measurable_id measurable_const)]
    refine congrArg (fun b => armIntegral (j:=j) h a z b * _) (funext fun y => ?_)
    exact energy_period v L h m y (init w) u' u

lemma kernel_pos (ht : 0 < δ) (x : Space) : kernel δ x ≠ 0 :=
  (ENNReal.ofReal_pos.2 (Sausage.heat_pos ht x)).ne'

lemma mean_mul (hh : 0 < h) (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ)
    (c : Arm j) (a z : Space) :
    mean v L h m c a z * kernel ((j+1:ℝ)*h) (z-a) =
      armIntegral h a z (fun w => energyLoad v L h m w c) := by
  rw [mean,mul_assoc,ENNReal.inv_mul_cancel (kernel_pos (by positivity) _) ENNReal.ofReal_ne_top,
    mul_one]

lemma charge_rate (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h) (m j : ℕ) :
    (charge hv L hh m j).Rate (((j+1:ℝ)*h)*strength v) := by
  intro w a z
  let c := init w
  let H := kernel ((j+1:ℝ)*h) (z-a)
  have hH : H ≠ 0 := kernel_pos (by positivity) _
  have hHt : H ≠ ∞ := ENNReal.ofReal_ne_top
  let p := ENNReal.ofReal (((j+1:ℝ)*h)*strength v)
  change ∫⁻ x in cell L, mean v L h m c (a+x) (z+x) ≤ p
  simp only [mean,add_sub_add_right_eq_sub,shift_arm hh _ _ _
    (measurable_energyLoad (w:=fun x : Arm j => x) (c:=fun _ => c)
      hv.measurable L h m measurable_id measurable_const)]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hH)]
  suffices he : (∫⁻ x in cell L, armIntegral h a z
      (fun b : Arm j => energyLoad v L h m (fun i => b i+x) c)) ≤ H*p by
    refine (mul_le_mul_left he H⁻¹).trans_eq ?_
    rw [mul_comm H,mul_assoc,ENNReal.mul_inv_cancel hH hHt,mul_one]
  have hm : Measurable fun q : Space × Arm j => legKernel (heat h) q.2 (fun _ => z) *
      energyLoad v L h m (fun i => q.2 i+q.1) c :=
    Measurable.mul (by fun_prop) (measurable_energyLoad hv.measurable L h m
      (by fun_prop) measurable_const)
  unfold armIntegral
  rw [lintegral_lintegral_swap hm.aemeasurable]
  change _ ≤ ENNReal.ofReal (heat ((j+1:ℝ)*h) (z-a)) * p
  rw [← DefectBound.armIntegral_const hh]
  refine lintegral_mono fun b => ?_
  rw [lintegral_const_mul _ (measurable_energyLoad (w:=fun x => fun i => b i+x)
    (c:=fun _ => c) hv.measurable L h m (by fun_prop) measurable_const)]
  exact mul_le_mul_right (energy_average hv hL hh m b c) _

end Bulk.Scan
