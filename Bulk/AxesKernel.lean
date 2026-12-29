module

public import Bulk.AxesSpace

/-! # Covariance of all lifted traces under coordinate permutations -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Axes

open MeasureTheory Set
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

variable (e : Perm (Fin 3))

lemma energy_eq (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : Fin n → Space) :
    energy (moved e v) L m (points e n X) = energy v L m X := by
  change energy (moved e v) L m (fun i => change e (X i)) = _
  simp only [energy, ← map_sub, pair]

lemma dyson_eq {U V : (Fin n → Space) → ℝ} (h : ∀ X, V (points e n X) = U X)
    (k : ℕ) (t : ℝ) (X Y : Fin n → Space) :
    dyson V k t (points e n X) (points e n Y) = dyson U k t X Y := by
  have hf (s : ℝ) (A B : Fin n → Space) :
      freeKernel s (points e n A) (points e n B) = freeKernel s A B := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change heat s (change e (B i) - change e (A i)) = _
    rw [← map_sub,heat,heat,LinearIsometryEquiv.norm_map]
  induction k generalizing t X Y with
  | zero => exact hf t X Y
  | succ k ih =>
    simp only [dyson]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← (mp e n).integral_comp']
    congr 1 with Q
    rw [hf,h,ih]

theorem kernel (v : Space → ℝ≥0∞) (L t : ℝ) (X Y : Fin n → Space) :
    planeKernel (moved e v) L t (points e n X) (points e n Y) = planeKernel v L t X Y := by
  refine iInf_congr fun m => tsum_congr fun k => ?_
  exact dyson_eq e (energy_eq e v L m) k t X Y

theorem trace (v : Space → ℝ≥0∞) (L T : ℝ) (π : Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
    liftTrace (moved e v) L T π (lift e n u) = liftTrace v L T π u := by
  unfold liftTrace
  have hp := cell_mp e L n
  unfold Limit.cellVol at hp
  rw [← hp.integral_comp (points e n).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun X => ?_)
  refine Eq.trans ?_ (kernel e v L (1/T) X fun i => X (π i) + period L (u i))
  refine congrArg (planeKernel (moved e v) L (1/T) (points e n X)) ?_
  funext i
  change change e (X (π i)) + period L (permute e (u i)) =
    change e (X (π i) + period L (u i))
  rw [period_eq,map_add]

lemma project (z : Space) (u : Fin n → Fin 3 → ℤ) :
    projected (change e z) (lift e n u) = projected z u :=
  Equiv.sum_comp e fun j => z j * ∑ i, (u i j : ℝ)

lemma twist (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) (θ : ℝ) :
    twistedZ (moved e v) L T n (change e z) θ = twistedZ v L T n z θ := by
  unfold twistedZ
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  rw [← (lift e n).tsum_eq]
  exact tsum_congr fun u => by rw [project,trace]

theorem stiffness_eq (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) (z : Space) :
    stiffness (moved e v) L T n (change e z) = stiffness v L T n z := by
  simp only [stiffness,twist]

end Bulk.Axes
