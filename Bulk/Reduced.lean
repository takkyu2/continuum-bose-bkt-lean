module

public import Bulk.Physical
import Bulk.ArmsCutShift
import Bulk.UnfoldGrid
import Bulk.GalerkinKernel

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

namespace Bulk.Kernel

open Cut Block Limit

variable {v : Space → ℝ≥0∞} {L t : ℝ} {n : ℕ}

theorem move_add (L : ℝ) (g : Move n) (Y : Fin n → Space) (a : Space) :
    move L g (fun i => Y i + a) = fun i => move L g Y i + a := by
  funext i
  unfold move
  exact add_right_comm _ _ _

theorem plane_add (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) (a : Space) :
    planeKernel v L t (fun i => X i + a) (fun i => Y i + a) =
      planeKernel v L t X Y := by
  rw [plane_eq hv hL ht, plane_eq hv hL ht]
  exact Galerkin.boundedKernel_add (V := fun _ => a)
    (fun X => ArmsCut.energy_translate v L (cutoff hv hL) X a) t X Y

theorem symHeat_add (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) (a : Space) :
    symHeat v L t (fun i => X i + a) (fun i => Y i + a) = symHeat v L t X Y := by
  refine tsum_congr fun g => ?_
  rw [move_add, lifted, lifted, plane_add hv hL ht]

theorem symHeat_left (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (X Y : Fin n → Space) (g : Move n) :
    symHeat v L t (move L g X) Y = symHeat v L t X Y :=
  (isFold_move hL n).tsum_left' (lifted_invariant hv hL ht) g X Y

theorem symHeat_right (hL : 0 < L) (X Y : Fin n → Space) (g : Move n) :
    symHeat v L t X (move L g Y) = symHeat v L t X Y :=
  (isFold_move hL n).tsum_act (lifted v L t X) g Y

theorem int_symHeat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P Q : Ω → Fin n → Space} {D : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hf : ∀ π : Equiv.Perm (Fin n), IsFrame μ P (fun A => Q A ∘ π) D) (hv : IsRepulsive v) :
    (∫⁻ A, symHeat v L t (P A) (Q A) ∂μ) =
      ENNReal.ofReal (shiftSum μ P (fun π A => Q A ∘ π) L (fun _ => 1) (planeKernel v L t)) := by
  have hp := isDominated_planeKernel (ι := Fin n) hv.measurable L ht
  have hm : ∀ g : Move n, Measurable fun A => lifted v L t (P A) (move L g (Q A)) :=
    fun g => ((hf g.perm).measurable_kernel hp L g.shift).ennreal_ofReal
  rw [← sum_tsum_lintegral hf hp hL ht isWeight_one fun _ => zero_le_one]
  unfold symHeat mass
  rw [lintegral_tsum fun g => (hm g).aemeasurable, tsum_move]
  simp only [ENNReal.ofReal_one, mul_one]
  rfl

theorem trace_symHeat (hL : 0 < L) (ht : 0 < t) (hv : IsRepulsive v) (n : ℕ) :
    (∫⁻ X, symHeat v L t X X ∂cellVol L n) = (n ! : ℝ≥0∞) *
      ENNReal.ofReal (closedSum L n (fun _ => 1) (planeKernel v L t)) := by
  have := isFiniteMeasure_cellVol hL n
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [int_symHeat (P := fun X => X) (Q := fun X => X) hL ht (isFrame_closed hL n) hv,
    closedSum, ← inv_factorial_mul_ofReal, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

def reduced (v : Space → ℝ≥0∞) (L t : ℝ) (n : ℕ) (x y : Space) : ℝ≥0∞ :=
  ∫⁻ X, symHeat v L t (Fin.cons x X : Fin (n + 1) → Space)
    (Fin.cons y X : Fin (n + 1) → Space) ∂cellVol L n

theorem reduced_eq (hL : 0 < L) (ht : 0 < t) (hv : IsRepulsive v) (n : ℕ) (x y : Space) :
    reduced v L t n x y = (n ! : ℝ≥0∞) *
      ENNReal.ofReal (openSum L n x y (planeKernel v L t)) := by
  have := isFiniteMeasure_cellVol hL n
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [reduced, int_symHeat (P := fun X => (Fin.cons x X : Fin (n + 1) → Space))
    (Q := fun X => (Fin.cons y X : Fin (n + 1) → Space)) hL ht (isFrame_open hL n x y) hv,
    openSum, ← inv_factorial_mul_ofReal, ← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _),
    one_mul]

theorem cons_add (x : Space) (X : Fin n → Space) (a : Space) :
    (Fin.cons (x + a) (fun i => X i + a) : Fin (n + 1) → Space) =
      fun i => (Fin.cons x X : Fin (n + 1) → Space) i + a := by
  funext i
  cases i using Fin.cases <;> simp

theorem measurable_two {Ω : Type*} [MeasurableSpace Ω]
    {K : (Fin n → Space) → (Fin n → Space) → ℝ≥0∞} {P Q : Ω → Fin n → Space}
    (hK : Measurable (Function.uncurry K)) (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun X => K (P X) (Q X) :=
  hK.comp (hP.prodMk hQ)

theorem reduced_translate (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x y a : Space) :
    reduced v L t n (x + a) (y + a) = reduced v L t n x y := by
  let F := fun X : Fin n → Space => symHeat v L t
    (Fin.cons (x + a) X : Fin (n + 1) → Space) (Fin.cons (y + a) X : Fin (n + 1) → Space)
  have hm : Measurable F := measurable_two (measurable_symHeat (n := n + 1) hv hL ht)
    (measurable_cons n (x + a)) (measurable_cons n (y + a))
  have hp : ∀ X (u : Fin n → Fin 3 → ℤ), F (fun i => X i + period L (u i)) = F X := by
    intro X u
    let g : Move (n + 1) := ⟨1, Fin.cons 0 u⟩
    have h : ∀ z : Space, (Fin.cons z (fun i => X i + period L (u i)) : Fin (n + 1) → Space) =
        move L g (Fin.cons z X) := by
      intro z
      funext i
      cases i using Fin.cases <;> simp [move, g, Unfold.period_zero]
    unfold F
    rw [h, h, symHeat_left hv hL ht, symHeat_right hL]
  refine (ArmsCut.setLIntegral_cell_translate hL hm hp a).symm.trans ?_
  refine lintegral_congr fun X => ?_
  unfold F
  rw [cons_add, cons_add, symHeat_add hv hL ht]

theorem reduced_diagonal (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x : Space) :
    ENNReal.ofReal (L ^ 3) * reduced v L t n x x =
      ((n + 1)! : ℝ≥0∞) * ENNReal.ofReal (closedSum L (n + 1) (fun _ => 1)
        (planeKernel v L t)) := by
  have h := fun y : Space => reduced_translate hv hL ht n x x (y - x)
  simp only [show ∀ b : Space, x + (b - x) = b from fun b => by abel] at h
  have hm : Measurable fun X : Fin (n + 1) → Space => symHeat v L t X X :=
    (measurable_symHeat (n := n + 1) hv hL ht).comp (measurable_id.prodMk measurable_id)
  rw [← trace_symHeat hL ht hv, cellVol, Unfold.restrict_cell_pi, Unfold.lintegral_pi_cons _ hm]
  have he : ∀ y, (∫⁻ X : Fin n → Space, symHeat v L t (Fin.cons y X : Fin (n + 1) → Space)
      (Fin.cons y X : Fin (n + 1) → Space) ∂Measure.pi fun _ => volume.restrict (cell L)) =
      reduced v L t n x x := by
    intro y
    refine Eq.trans ?_ (h y)
    rw [reduced, cellVol, Unfold.restrict_cell_pi]
  simp_rw [he]
  rw [setLIntegral_const, Unfold.volume_cell hL, mul_comm]

theorem reduced_am (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) (x y : Space) :
    reduced v L t n x y ≤ reduced v L t n x x := by
  have he := reduced_translate hv hL ht n x x (y - x)
  rw [show x + (y - x) = y by abel] at he
  rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, two_mul (reduced v L t n x x)]
  calc _ ≤ reduced v L t n x x + reduced v L t n y y := by
        have hm : Measurable fun X : Fin n → Space => symHeat v L t (Fin.cons x X : Fin (n + 1) → Space)
            (Fin.cons x X : Fin (n + 1) → Space) :=
          measurable_two (measurable_symHeat (n := n + 1) hv hL ht)
            (measurable_cons n x) (measurable_cons n x)
        rw [reduced, reduced, reduced, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          ← lintegral_add_left hm]
        exact lintegral_mono fun X => symHeat_am hv hL ht _ _
    _ = _ := by rw [he]

end Bulk.Kernel
