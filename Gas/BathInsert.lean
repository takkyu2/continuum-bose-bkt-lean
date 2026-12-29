module

public import Gas.BathAverage

/-! # Inserting a fixed family, even with a restriction on the old winding -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Bath
open Disk LoopBounds

variable {j n k : ℕ} {L ρ h : ℝ}

def entry (j k : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(k * (2 * Real.pi * ((j:ℝ)+1) * h))))

lemma along_aux {S : Type*} [MeasurableSpace S] {f : Paths j k → Paths j n → ℝ}
    (hf : Measurable (Function.uncurry f)) (u : Paths j k)
    {v : S → Paths j n} (hv : Measurable v) : Measurable fun x => f u (v x) :=
  hf.comp ((measurable_const (a := u)).prodMk hv)

lemma along (ρ L h : ℝ) (m : ℕ) (u : Paths j k) {S : Type*} [MeasurableSpace S]
    {v : S → Paths j n} (hv : Measurable v) :
    Measurable fun x => cross ρ L h m u (v x) :=
  along_aux (cross_meas ρ L h m) u hv

theorem mean_cost (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h)
    (hn : (n:ℝ) ≤ 2*ρ*L^2) (m : ℕ) (u : Paths j k) (v : Paths j n) :
    ENNReal.ofReal (L^2) * entry j k h ≤
      ∫⁻ y in cell L, ENNReal.ofReal (Real.exp (-cross ρ L h m u (shift v (fun _ => y)))) := by
  let a (y : Plane) := cross ρ L h m u (shift v (fun _ => y))
  have hm : Measurable a := along ρ L h m u
    (measurable_shift measurable_const (measurable_pi_iff.mpr fun _ => measurable_id))
  have hv : (∫⁻ _y in cell L, (1 : ℝ≥0∞)) = ENNReal.ofReal (L^2) := by
    rw [setLIntegral_const, one_mul, volume_cell hL]
  have hi := jensen_lower (D := fun _ => 1) (ν := volume.restrict (cell L))
    measurable_const hm (fun y => cross_nonneg ρ L hh m u _)
    (b := k * (2 * Real.pi * ((j:ℝ)+1) * h)) (by positivity)
    (by rw [hv]; exact ENNReal.ofReal_ne_top)
    (by simp only [hv,one_mul]; exact cross_bound hρ hL hh hn m u v)
  simpa only [hv,one_mul,entry,a] using hi

theorem insert (hρ : 0 < ρ) (hL : 0 < L) (hh : 0 < h)
    (hn : (n:ℝ) ≤ 2*ρ*L^2) (m : ℕ) (u : Paths j k) {f : Paths j n → ℝ≥0∞}
    (hf : Measurable f) (hp : Bath.Periodic L f)
    (hi : ∀ v a, f (shift v (fun _ => a)) = f v) :
    entry j k h * (∫⁻ v, f v ∂(Measure.pi fun _ => planeLegs L j)) ≤
      ∫⁻ v, f v * ENNReal.ofReal (Real.exp (-cross ρ L h m u v))
        ∂(Measure.pi fun _ => planeLegs L j) := by
  let μ := Measure.pi fun _ : Fin n => planeLegs L j
  let g (v : Paths j n) := f v * ENNReal.ofReal (Real.exp (-cross ρ L h m u v))
  have hg : Measurable g := hf.mul (along ρ L h m u measurable_id).neg.exp.ennreal_ofReal
  have gp : Bath.Periodic L g := by
    intro v r
    unfold g
    rw [hp v r, cross_period]
  have hm : Measurable (Function.uncurry fun v y => g (shift v (fun _ => y))) :=
    hg.comp (measurable_shift measurable_fst (measurable_pi_iff.mpr fun _ => measurable_snd))
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)).ne'
    ENNReal.ofReal_ne_top).mp
  change ENNReal.ofReal (L^2) * (entry j k h * ∫⁻ v, f v ∂μ) ≤ ENNReal.ofReal (L^2) * ∫⁻ v, g v ∂μ
  have he : (∫⁻ v, (∫⁻ y in cell L, g (shift v (fun _ => y))) ∂μ) =
      ENNReal.ofReal (L^2) * ∫⁻ v, g v ∂μ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    unfold μ
    simp_rw [int_shift hL hg gp]
    rw [setLIntegral_const, volume_cell hL, mul_comm]
  rw [← he, ← mul_assoc, ← lintegral_const_mul _ hf]
  refine lintegral_mono fun v => ?_
  rw [mul_comm]
  refine (mul_le_mul_right (mean_cost hρ hL hh hn m u v) _).trans_eq ?_
  have ha : Measurable fun y : Plane => ENNReal.ofReal (Real.exp (-cross ρ L h m u
      (shift v (fun _ => y)))) :=
    (along ρ L h m u (measurable_shift (measurable_const (a := v))
      (measurable_pi_iff.mpr fun _ => measurable_id))).neg.exp.ennreal_ofReal
  rw [← lintegral_const_mul _ ha]
  exact lintegral_congr fun y => by unfold g; rw [hi]

end BoseGas2D.Gas.Bath
