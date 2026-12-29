module

public import BoseGas2D.Gas.UnfoldGrid
public import BoseGas2D.Gas.LegsBasic
public import BoseGas2D.Gas.DiskArea
public import Gas.Insert
import BoseGas2D.Gas.ArmsCutShift
import BoseGas2D.Gas.LoopBoundsHeat

/-! # Common shifts of a family of interacting paths with periodic start coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Bath
open Unfold Disk

abbrev Leg (j : ℕ) := Fin (j+1) → Plane
abbrev Paths (j n : ℕ) := Fin n → Leg j

variable {j n k : ℕ} {L ρ h : ℝ}

def shift (v : Paths j n) (a : Fin n → Plane) : Paths j n :=
  fun i s => v i s + a i

def Periodic (L : ℝ) (f : Paths j n → ℝ≥0∞) : Prop :=
  ∀ v (u : Fin n → Fin 2 → ℤ), f (shift v (period L ∘ u)) = f v

lemma measurable_shift {S : Type*} [MeasurableSpace S] {v : S → Paths j n} {a : S → Fin n → Plane}
    (hv : Measurable v) (ha : Measurable a) : Measurable fun x => shift (v x) (a x) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t =>
    ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp hv)).add
      ((measurable_pi_apply i).comp ha)

def join (X : Fin n → Plane) (Q : Fin n → Fin j → Plane) : Paths j n :=
  fun i => Fin.cons (X i) (Q i)

lemma measurable_join : Measurable (Function.uncurry (join (j := j) (n := n))) :=
  measurable_pi_iff.mpr fun i => measurable_cons
    ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

lemma join_shift (X a : Fin n → Plane) (Q : Fin n → Fin j → Plane) :
    shift (join X Q) a = join (X + a) (Q + fun i _ => a i) := by
  funext i t
  cases t using Fin.cases <;> simp [shift,join]

theorem int_shift (hL : 0 < L) {f : Paths j n → ℝ≥0∞} (hm : Measurable f)
    (hp : Periodic L f) (y : Plane) :
    ∫⁻ v, f (shift v (fun _ => y)) ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ v, f v ∂(Measure.pi fun _ => planeLegs L j) := by
  let g (X : Fin n → Plane) := ∫⁻ Q : Fin n → Fin j → Plane, f (join X Q)
  have hg : Measurable g := (hm.comp measurable_join).lintegral_prod_right'
  have he (X a : Fin n → Plane) :
      (∫⁻ Q : Fin n → Fin j → Plane, f (shift (join X Q) a)) = g (X+a) := by
    simp only [join_shift]
    exact lintegral_add_right_eq_self (fun Q => f (join (X+a) Q)) (fun i _ => a i)
  have gp : ∀ X (u : Fin n → Fin 2 → ℤ), g (fun i => X i + period L (u i)) = g X := by
    intro X u
    refine (he X (period L ∘ u)).symm.trans ?_
    exact lintegral_congr fun Q => hp (join X Q) u
  have hm' : Measurable fun v => f (shift v (fun _ => y)) :=
    hm.comp (measurable_shift measurable_id measurable_const)
  rw [lintegral_family_planeLegs L hm',lintegral_family_planeLegs L hm,← restrict_cell_pi L n]
  exact (lintegral_congr (fun X => he X (fun _ => y))).trans (ArmsCut.setLIntegral_cell_translate hL hg gp y)

lemma energy_shift (ρ L h : ℝ) (m : ℕ) (w v : Leg j) (y : Plane) :
    legEnergy (disk ρ) L h m (fun s => w s + y) (fun s => v s + y) =
    legEnergy (disk ρ) L h m w v := by simp [legEnergy]

lemma energy_period (ρ L h : ℝ) (m : ℕ) (w v : Leg j) (u : Fin 2 → ℤ) :
    legEnergy (disk ρ) L h m (fun s => w s + period L u) v =
    legEnergy (disk ρ) L h m w v := by
  simp only [legEnergy, add_sub_right_comm _ (period L u),torusNorm_add_period]

end BoseGas2D.Gas.Bath
