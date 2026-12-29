module

public import Gas.Physical
import BoseGas2D.Gas.ArmsCutShift
import BoseGas2D.Gas.UnfoldGrid
import BoseGas2D.Gas.GalerkinKernel

/-!
# The normalized one-particle density matrix

The integral of the open kernel over the diagonal gives exactly the
particle count times the partition function. All sums are taken over the
physical permutations and the individual lifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Disk

open Cut Block Limit

variable {ρ L t : ℝ} {n : ℕ}

theorem move_add (L : ℝ) (g : Move n) (Y : Fin n → Plane) (a : Plane) :
    move L g (fun i => Y i + a) = fun i => move L g Y i + a := by
  funext i
  unfold move
  exact add_right_comm _ _ _

theorem plane_add (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) (a : Plane) :
    planeKernel (disk ρ) L t (fun i => X i + a) (fun i => Y i + a) =
      planeKernel (disk ρ) L t X Y := by
  rw [plane_eq hρ L ht, plane_eq hρ L ht]
  exact Galerkin.boundedKernel_add (V := fun _ => a)
    (fun X => ArmsCut.energy_translate (disk ρ) L 1 X a) t X Y

theorem symHeat_add (hρ : 1 ≤ ρ) (L : ℝ) (ht : 0 < t) (X Y : Fin n → Plane) (a : Plane) :
    symHeat ρ L t (fun i => X i + a) (fun i => Y i + a) = symHeat ρ L t X Y := by
  refine tsum_congr fun g => ?_
  rw [move_add, lifted, lifted, plane_add hρ L ht]

theorem symHeat_left (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Plane) (g : Move n) :
    symHeat ρ L t (move L g X) Y = symHeat ρ L t X Y :=
  (isFold_move hL n).tsum_left' (lifted_invariant hρ L ht) g X Y

theorem symHeat_right (hL : 0 < L) (X Y : Fin n → Plane) (g : Move n) :
    symHeat ρ L t X (move L g Y) = symHeat ρ L t X Y :=
  (isFold_move hL n).tsum_act (lifted ρ L t X) g Y

theorem int_symHeat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P Q : Ω → Fin n → Plane} {D : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hf : ∀ π : Equiv.Perm (Fin n), IsFrame μ P (fun A => Q A ∘ π) D) (ρ : ℝ) :
    (∫⁻ A, symHeat ρ L t (P A) (Q A) ∂μ) =
      ENNReal.ofReal (shiftSum μ P (fun π A => Q A ∘ π) L (fun _ => 1) (planeKernel (disk ρ) L t)) := by
  have hp := isDominated_planeKernel (ι := Fin n) (measurable_disk ρ) L ht
  have hm : ∀ g : Move n, Measurable fun A => lifted ρ L t (P A) (move L g (Q A)) :=
    fun g => ((hf g.perm).measurable_kernel hp L g.shift).ennreal_ofReal
  rw [← sum_tsum_lintegral hf hp hL ht isWeight_one fun _ => zero_le_one]
  unfold symHeat mass
  rw [lintegral_tsum fun g => (hm g).aemeasurable, tsum_move]
  simp only [ENNReal.ofReal_one, mul_one]
  rfl

theorem trace_symHeat (hL : 0 < L) (ht : 0 < t) (ρ : ℝ) (n : ℕ) :
    (∫⁻ X, symHeat ρ L t X X ∂cellVol L n) = (n ! : ℝ≥0∞) *
      ENNReal.ofReal (closedSum L n (fun _ => 1) (planeKernel (disk ρ) L t)) := by
  have := isFiniteMeasure_cellVol hL n
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [int_symHeat (P := fun X => X) (Q := fun X => X) hL ht (isFrame_closed hL n) ρ,
    closedSum, ← inv_factorial_mul_ofReal, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

def reduced (ρ L t : ℝ) (n : ℕ) (x y : Plane) : ℝ≥0∞ :=
  ∫⁻ X, symHeat ρ L t (Fin.cons x X : Fin (n + 1) → Plane)
    (Fin.cons y X : Fin (n + 1) → Plane) ∂cellVol L n

theorem reduced_eq (hL : 0 < L) (ht : 0 < t) (ρ : ℝ) (n : ℕ) (x y : Plane) :
    reduced ρ L t n x y = (n ! : ℝ≥0∞) *
      ENNReal.ofReal (openSum L n x y (planeKernel (disk ρ) L t)) := by
  have := isFiniteMeasure_cellVol hL n
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [reduced, int_symHeat (P := fun X => (Fin.cons x X : Fin (n + 1) → Plane))
    (Q := fun X => (Fin.cons y X : Fin (n + 1) → Plane)) hL ht (isFrame_open hL n x y) ρ,
    openSum, ← inv_factorial_mul_ofReal, ← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _),
    one_mul]

theorem cons_add (x : Plane) (X : Fin n → Plane) (a : Plane) :
    (Fin.cons (x + a) (fun i => X i + a) : Fin (n + 1) → Plane) =
      fun i => (Fin.cons x X : Fin (n + 1) → Plane) i + a := by
  funext i
  cases i using Fin.cases <;> simp

theorem measurable_two {Ω : Type*} [MeasurableSpace Ω]
    {K : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞} {P Q : Ω → Fin n → Plane}
    (hK : Measurable (Function.uncurry K)) (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun X => K (P X) (Q X) :=
  hK.comp (hP.prodMk hQ)

theorem reduced_translate (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x y a : Plane) :
    reduced ρ L t n (x + a) (y + a) = reduced ρ L t n x y := by
  let F := fun X : Fin n → Plane => symHeat ρ L t
    (Fin.cons (x + a) X : Fin (n + 1) → Plane) (Fin.cons (y + a) X : Fin (n + 1) → Plane)
  have hm : Measurable F := measurable_two (measurable_symHeat (n := n + 1) hρ hL ht)
    (measurable_cons n (x + a)) (measurable_cons n (y + a))
  have hp : ∀ X (u : Fin n → Fin 2 → ℤ), F (fun i => X i + period L (u i)) = F X := by
    intro X u
    let g : Move (n + 1) := ⟨1, Fin.cons 0 u⟩
    have h : ∀ z : Plane, (Fin.cons z (fun i => X i + period L (u i)) : Fin (n + 1) → Plane) =
        move L g (Fin.cons z X) := by
      intro z
      funext i
      cases i using Fin.cases <;> simp [move, g, Unfold.period_zero]
    unfold F
    rw [h, h, symHeat_left hρ hL ht, symHeat_right hL]
  refine (ArmsCut.setLIntegral_cell_translate hL hm hp a).symm.trans ?_
  refine lintegral_congr fun X => ?_
  unfold F
  rw [cons_add, cons_add, symHeat_add hρ L ht]

theorem reduced_diagonal (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x : Plane) :
    ENNReal.ofReal (L ^ 2) * reduced ρ L t n x x =
      ((n + 1)! : ℝ≥0∞) * ENNReal.ofReal (closedSum L (n + 1) (fun _ => 1)
        (planeKernel (disk ρ) L t)) := by
  have h := fun y : Plane => reduced_translate hρ hL ht n x x (y - x)
  simp only [show ∀ b : Plane, x + (b - x) = b from fun b => by abel] at h
  have hm : Measurable fun X : Fin (n + 1) → Plane => symHeat ρ L t X X :=
    (measurable_symHeat (n := n + 1) hρ hL ht).comp (measurable_id.prodMk measurable_id)
  rw [← trace_symHeat hL ht, cellVol, Unfold.restrict_cell_pi, Unfold.lintegral_pi_cons _ hm]
  have he : ∀ y, (∫⁻ X : Fin n → Plane, symHeat ρ L t (Fin.cons y X : Fin (n + 1) → Plane)
      (Fin.cons y X : Fin (n + 1) → Plane) ∂Measure.pi fun _ => volume.restrict (cell L)) =
      reduced ρ L t n x x := by
    intro y
    refine Eq.trans ?_ (h y)
    rw [reduced, cellVol, Unfold.restrict_cell_pi]
  simp_rw [he]
  rw [setLIntegral_const, Unfold.volume_cell hL, mul_comm]

theorem reduced_am (hρ : 1 ≤ ρ) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x y : Plane) :
    reduced ρ L t n x y ≤ reduced ρ L t n x x := by
  have he := reduced_translate hρ hL ht n x x (y - x)
  rw [show x + (y - x) = y by abel] at he
  rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, two_mul (reduced ρ L t n x x)]
  calc _ ≤ reduced ρ L t n x x + reduced ρ L t n y y := by
        have hm : Measurable fun X : Fin n → Plane => symHeat ρ L t (Fin.cons x X : Fin (n + 1) → Plane)
            (Fin.cons x X : Fin (n + 1) → Plane) :=
          measurable_two (measurable_symHeat (n := n + 1) hρ hL ht)
            (measurable_cons n x) (measurable_cons n x)
        rw [reduced, reduced, reduced, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          ← lintegral_add_left hm]
        exact lintegral_mono fun X => symHeat_am hρ hL ht _ _
    _ = _ := by rw [he]

end BoseGas2D.Gas.Disk
