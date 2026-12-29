module

public import BoseGas2D.Gas.ShortageOrbital

/-!
# A symmetric product state for particle insertion

The orbital is supported in the interiors of the boxes to be filled. This
lemma records the normalization and kinetic cost for any particle count.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace BoseGas2D.Gas.Shortage

def packet (f : Plane → ℝ) (n : ℕ) (X : Fin n → Plane) : ℝ := ∏ i, f (X i)

variable {L M e : ℝ} {n : ℕ} {f : Plane → ℝ}

theorem packet_cons (f : Plane → ℝ) (z : Plane) (X : Fin n → Plane) :
    packet f (n + 1) (Fin.cons z X) = f z * packet f n X := by
  simp [packet, Fin.prod_univ_succ]

theorem packet_period (hf : IsOrbital L f M e) (n : ℕ) : IsPeriodic L (packet f n) := by
  intro X u
  exact Finset.prod_congr rfl (fun i _ => hf.period (X i) (u i))

theorem packet_symm (f : Plane → ℝ) (π : Equiv.Perm (Fin n)) (X : Fin n → Plane) :
    packet f n (X ∘ π) = packet f n X :=
  Equiv.prod_comp π (fun i => f (X i))

theorem packet_tame (hf : IsOrbital L f M e) (n : ℕ) : IsTame (packet f n) := by
  unfold packet
  refine isTame_prod (f := fun (i : Fin n) (X : Fin n → Plane) => f (X i)) _ fun i _ => hf.tame.comp ⟨1, ?_⟩
  exact LipschitzWith.of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist X Y i

theorem packet_diff (hf : IsOrbital L f M e) (n : ℕ) : Differentiable ℝ (packet f n) := by
  unfold packet
  have h := hf.differentiable
  fun_prop

theorem packet_norm (hL : 0 < L) (hf : IsOrbital L f M e) (n : ℕ) :
    ∫ X in cells (Fin n) L, packet f n X ^ 2 = 1 := by
  induction n with
  | zero =>
    simp [packet, Measure.real, volume_cells hL]
  | succ n ih =>
    rw [integral_cells_cons ((packet_tame hf (n + 1)).isBdd.sq.integrableOn_cells hL)]
    simp_rw [packet_cons, mul_pow, integral_mul_const, hf.norm, one_mul]
    exact ih

theorem packet_deriv (hf : IsOrbital L f M e) (z v : Plane) (X W : Fin n → Plane) :
    fderiv ℝ (packet f (n + 1)) (Fin.cons z X) (Fin.cons v W) =
      fderiv ℝ f z v * packet f n X + f z * fderiv ℝ (packet f n) X W := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Plane) 0
  have eh : packet f (n + 1) = fun Y => f (P Y) * packet f n (tailL n Y) := by
    funext Y
    exact Fin.prod_univ_succ _
  have hh := (hf.differentiable (P (Fin.cons z X))).hasFDerivAt.comp
    (Fin.cons z X) P.hasFDerivAt
  have ht := (packet_diff hf n (tailL n (Fin.cons z X))).hasFDerivAt.comp
    (Fin.cons z X) (tailL n).hasFDerivAt
  erw [eh, (hh.mul ht).fderiv]
  simp [Function.comp, P, tailL_apply]
  ring

theorem packet_grad (hf : IsOrbital L f M e) (z : Plane) (X : Fin n → Plane) :
    gradSq (packet f (n + 1)) (Fin.cons z X) =
      gradP f z * packet f n X ^ 2 + f z ^ 2 * gradSq (packet f n) X := by
  rw [gradSq_cons, gradP, gradSq]
  simp only [packet_deriv hf, map_zero, mul_zero, zero_mul, add_zero, zero_add,
    mul_pow, Finset.sum_mul, Finset.mul_sum]

theorem packet_kinetic (hL : 0 < L) (hf : IsOrbital L f M e) (n : ℕ) :
    ∫ X in cells (Fin n) L, gradSq (packet f n) X ≤ n * e := by
  induction n with
  | zero => simp [gradSq]
  | succ n ih =>
    rw [integral_cells_cons ((packet_tame hf (n + 1)).isBdd_gradSq.integrableOn_cells hL)]
    have aux (X : Fin n → Plane) :
        ∫ z in cell L, gradSq (packet f (n + 1)) (Fin.cons z X) =
          (∫ z in cell L, gradP f z) * packet f n X ^ 2 + gradSq (packet f n) X := by
      simp_rw [packet_grad hf]
      rw [integral_add ((hf.tame.isBdd_gradP.integrableOn_cell hL).mul_const _)
        ((hf.tame.isBdd.sq.integrableOn_cell hL).mul_const _), integral_mul_const,
        integral_mul_const, hf.norm, one_mul]
    simp_rw [aux]
    rw [integral_add (((packet_tame hf n).isBdd.sq.integrableOn_cells hL).const_mul _)
      ((packet_tame hf n).isBdd_gradSq.integrableOn_cells hL), integral_const_mul,
      packet_norm hL hf, mul_one, Nat.cast_succ]
    linarith [hf.energy]

end BoseGas2D.Gas.Shortage
