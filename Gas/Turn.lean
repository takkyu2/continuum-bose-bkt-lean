module

public import Gas.Physics
import BoseGas2D.Gas.GalerkinKernel
import BoseGas2D.Gas.UnfoldHeat

/-! # Quarter turns of the trace on a half-open square -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BoseGas2D.Gas.Disk.Turn

open Limit

variable {ρ L t : ℝ} {n : ℕ}

def turn : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := WithLp.toLp 2 ![-x 1,x 0]
  invFun x := WithLp.toLp 2 ![x 1,-x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]

def turnZ : Equiv.Perm (Fin 2 → ℤ) where
  toFun u := ![-u 1,u 0]
  invFun u := ![u 1,-u 0]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp

def lifts (n : ℕ) : Equiv.Perm (Fin n → Fin 2 → ℤ) :=
  Equiv.piCongrRight fun _ => turnZ

theorem period_turn (L : ℝ) (u : Fin 2 → ℤ) :
    period L (turnZ u) = turn (period L u) := by
  ext i
  fin_cases i <;> simp [period, turnZ, turn]

theorem norm_turn (L : ℝ) (x : Plane) : torusNorm L (turn x) = torusNorm L x := by
  unfold torusNorm
  rw [← Equiv.iInf_comp turnZ]
  simp only [period_turn, ← map_add, LinearIsometryEquiv.norm_map]

def corner (L : ℝ) : Plane := WithLp.toLp 2 ![L,0]

def affine (L : ℝ) : Plane ≃ᵐ Plane :=
  turn.toMeasurableEquiv.trans (MeasurableEquiv.addRight (corner L))

theorem ae_pre (L : ℝ) : (affine L) ⁻¹' cell L =ᵐ[volume] cell L := by
  have hp : ∀ᵐ x : Plane, x 1 ∈ Ico 0 L ↔ x 1 ∈ Ioc 0 L := by
    have hi : ∀ᵐ x : ℝ, x ∈ Ico 0 L ↔ x ∈ Ioc 0 L := Ico_ae_eq_Ioc.mem_iff
    have he : ∀ᵐ f : Fin 2 → ℝ, f 1 ∈ Ico 0 L ↔ f 1 ∈ Ioc 0 L :=
      (Measure.quasiMeasurePreserving_eval (fun _ => (volume : Measure ℝ)) (1 : Fin 2)).ae hi
    exact (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.ae he
  filter_upwards [hp] with x hx
  change affine L x ∈ cell L ↔ x ∈ cell L
  have e : ∀ z, z ∈ cell L ↔ z 0 ∈ Ico 0 L ∧ z 1 ∈ Ico 0 L :=
    fun z => Fin.forall_fin_two
  rw [e, e x, hx]
  change (-x 1 + L ∈ Ico 0 L ∧ x 0 + 0 ∈ Ico 0 L) ↔ _
  simp only [Set.mem_Ico, Set.mem_Ioc, add_zero]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨c, by linarith, by linarith⟩
  · rintro ⟨c,a,b⟩
    exact ⟨⟨by linarith, by linarith⟩,c⟩

def points (L : ℝ) (n : ℕ) : (Fin n → Plane) ≃ᵐ (Fin n → Plane) :=
  MeasurableEquiv.piCongrRight fun _ => affine L

theorem mp (L : ℝ) : MeasurePreserving (affine L) volume volume :=
  turn.measurePreserving.add_right volume (corner L)

theorem mp_points (L : ℝ) (n : ℕ) : MeasurePreserving (points L n) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => mp L)

theorem mp_trace (L : ℝ) (n : ℕ) :
    MeasurePreserving (points L n) (cellVol L n) (cellVol L n) := by
  have h := (mp L).restrict_preimage (Unfold.measurableSet_cell L)
  rw [Measure.restrict_congr_set (ae_pre L)] at h
  have he : {X : Fin n → Plane | ∀ i, X i ∈ cell L} = univ.pi (fun _ => cell L) := by
    ext X; simp
  rw [cellVol, he, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ => h)

theorem affine_sub (L : ℝ) (x y : Plane) :
    affine L x - affine L y = turn (x - y) := by
  change turn x + corner L - (turn y + corner L) = _
  rw [add_sub_add_right_eq_sub, map_sub]

theorem kernel (ρ L t : ℝ) (X Y : Fin n → Plane) :
    planeKernel (disk ρ) L t (points L n X) (points L n Y) = planeKernel (disk ρ) L t X Y := by
  refine iInf_congr fun m => tsum_congr fun k => ?_
  refine Galerkin.dyson_equiv (points L n) (mp_points L n) ?_ ?_ k t X Y
  · intro s U V
    refine Finset.prod_congr rfl fun i _ => ?_
    change heat s (affine L (V i) - affine L (U i)) = _
    rw [affine_sub, heat, heat, LinearIsometryEquiv.norm_map]
  · intro U
    change energy _ L m (fun i => affine L (U i)) = _
    simp only [energy, affine_sub, norm_turn]

theorem weight (ρ L t : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    wTrace ρ L t π (lifts n u) = wTrace ρ L t π u := by
  unfold wTrace shiftTrace
  rw [← (mp_trace L n).integral_comp (points L n).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun X => ?_)
  refine Eq.trans ?_ (kernel ρ L t X fun i => X (π i) + period L (u i))
  refine congrArg (planeKernel (disk ρ) L t (points L n X)) ?_
  funext i
  change turn (X (π i)) + corner L + period L (turnZ (u i)) =
    turn (X (π i) + period L (u i)) + corner L
  rw [period_turn, map_add, add_right_comm]

end BoseGas2D.Gas.Disk.Turn
