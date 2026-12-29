module

public import Bulk.DilatePartition

/-! # Permuting the coordinate axes also permutes the potential -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Axes

open MeasureTheory Set
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

def change (e : Perm (Fin 3)) : Space ≃ₗᵢ[ℝ] Space where
  toFun x := WithLp.toLp 2 fun j => x (e j)
  invFun x := WithLp.toLp 2 fun j => x (e.symm j)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e (fun j => ‖x j‖^2)

def moved (e : Perm (Fin 3)) (v : Space → ℝ≥0∞) (x : Space) := v ((change e).symm x)

variable (e : Perm (Fin 3))

lemma legal (hv : IsRepulsive v) : IsRepulsive (moved e v) := by
  obtain ⟨A,ha,hA⟩ := hv.bounded
  obtain ⟨R,hr,hR⟩ := hv.finite_range
  refine ⟨hv.measurable.comp (change e).symm.continuous.measurable,?_,
    ⟨A,ha,fun _ => hA _⟩,⟨R,hr,fun x hx => hR _ ?_⟩⟩
  · intro z
    rw [moved,moved,map_neg,hv.even]
  · rwa [LinearIsometryEquiv.norm_map]

lemma mass (hv : IsRepulsive v) : strength (moved e v) = strength v := by
  unfold strength moved
  rw [(change e).symm.measurePreserving.lintegral_comp hv.measurable]

def permute : Perm (Fin 3 → ℤ) where
  toFun u := fun j => u (e j)
  invFun u := fun j => u (e.symm j)
  left_inv u := by ext j;simp
  right_inv u := by ext j;simp

def lift (n : ℕ) : Perm (Fin n → Fin 3 → ℤ) :=
  Equiv.piCongrRight fun _ => permute e

lemma period_eq (L : ℝ) (u : Fin 3 → ℤ) :
    period L (permute e u) = change e (period L u) := rfl

lemma pair (v : Space → ℝ≥0∞) (L : ℝ) (x : Space) :
    pairValue (moved e v) L (change e x) = pairValue v L x := by
  unfold pairValue
  rw [← (permute e).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [period_eq,← map_add,← map_neg,moved,moved,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

def points (n : ℕ) : (Fin n → Space) ≃ᵐ (Fin n → Space) :=
  MeasurableEquiv.piCongrRight fun _ => (change e).toMeasurableEquiv

lemma mp (n : ℕ) : MeasurePreserving (points e n) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => (change e).measurePreserving)

lemma cell_mp (L : ℝ) (n : ℕ) :
    MeasurePreserving (points e n) (Limit.cellVol L n) (Limit.cellVol L n) := by
  have h := ((change e).measurePreserving).restrict_preimage (Unfold.measurableSet_cell L)
  have he : (change e) ⁻¹' cell L = cell L := by
    ext x
    change (∀ i, x (e i) ∈ Ico 0 L) ↔ ∀ i, x i ∈ Ico 0 L
    refine ⟨fun h i => ?_,fun h i => h _⟩
    simpa using h (e.symm i)
  rw [he] at h
  have hs : {X : Fin n → Space | ∀ i, X i ∈ cell L} = univ.pi (fun _ => cell L) := by ext; simp
  rw [Limit.cellVol, hs, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ => h)

end Bulk.Axes
