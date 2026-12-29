module

public import Bulk.Packet
public import Bulk.ShortagePotential
public import Bulk.ThickRatio
import Bulk.ShortageProduct

/-!
# Internal repulsion of an inserted packet

Only pairs in distinct groups are separated by the support condition.
Pairs in the packet are paid for by integrating the actual interaction
against the two independent orbital densities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Bulk.Shortage

variable {ρ L e M : ℝ} {f : Space → ℝ}

def pairV (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) (x y : Space) : ℝ :=
  (min (pairValue v L (x - y)) (m : ℝ≥0∞)).toReal

theorem bounded_pair {v : Space → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) (y : Space) : IsBdd fun x => pairV v L m x y := by
  refine ⟨?_, m, fun x => ?_⟩
  · exact (((measurable_pairValue hv L).comp
      (measurable_id.sub_const y)).min measurable_const).ennreal_toReal
  · change |pairV v L m x y| ≤ (m : ℝ)
    rw [pairV, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans_eq
      (ENNReal.toReal_natCast m)

theorem pair_average {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (ht : strength v ≤ 16/ρ)
    (hρ : 0 < ρ) (hL : 0 < L) (m : ℕ) (hf : IsOrbital L f M e) (y : Space) :
    ∫ x in cell L, pairV v L m x y * f x ^ 2 ≤ (1 / ρ * M) * 16 := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (hf.sq_le 0)
  have hi := ((bounded_pair hv.measurable L m y).mul hf.tame.isBdd.sq).integrableOn_cell hL
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 / ρ * M * 16)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  calc
    _ ≤ ∫⁻ x in cell L, pairValue v L (x-y) * ENNReal.ofReal M := by
      refine lintegral_mono fun x => ?_
      rw [ENNReal.ofReal_mul (by unfold pairV; positivity),pairV,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _))]
      exact mul_le_mul' (min_le_left _ _) (ENNReal.ofReal_le_ofReal (hf.sq_le _))
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,pair_integral hv hL,
        ← ENNReal.ofReal_mul (strength_nn _)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ht hM).trans_eq
        (by ring))

theorem energy_cons (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (X : Fin n → Space) (z : Space) :
    energy v L m (Fin.cons z X : Fin (n + 1) → Space) =
      energy v L m X + ∑ i, pairV v L m z (X i) := by
  have h (i : Fin n) : pairValue v L (X i - z) = pairValue v L (z - X i) := by
    rw [← pairValue_neg, neg_sub]
  have hne : ∀ i : Fin n, (0 : Fin (n + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
  simp only [energy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_inj,
    Fin.succ_ne_zero, hne, if_true, if_false, Finset.sum_add_distrib, h, pairV]
  ring

theorem packet_potential {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (ht : strength v ≤ 16/ρ)
    (hρ : 0 < ρ) (hL : 0 < L) (m : ℕ) (hf : IsOrbital L f M e) (n : ℕ) :
    ∫ X in cells (Fin n) L, energy v L m X * packet f n X ^ 2 ≤
      (n : ℝ) * (n - 1) / 2 * (1 / ρ * M * 16) := by
  let U := fun (n : ℕ) => energy v L m (ι := Fin n)
  have hI (k : ℕ) : IntegrableOn (fun X => U k X * packet f k X ^ 2) (cells (Fin k) L) :=
    ((isBdd_of_isPotential (isPotential_energy hv.measurable L m k)).mul
      (packet_tame hf k).isBdd.sq).integrableOn_cells hL
  let C := 1 / ρ * M * 16
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have hcross (X : Fin n → Space) : IntegrableOn
        (fun z => ∑ i, pairV v L m z (X i) * f z ^ 2) (cell L) :=
      (isBdd_sum _ (fun i _ => (bounded_pair hv.measurable L m (X i)).mul hf.tame.isBdd.sq)).integrableOn_cell hL
    have hy (X : Fin n → Space) :
        ∫ z in cell L, U (n + 1) (Fin.cons z X) * packet f (n + 1) (Fin.cons z X) ^ 2 ≤
          U n X * packet f n X ^ 2 + (n * C) * packet f n X ^ 2 := by
      have he (z : Space) : U (n + 1) (Fin.cons z X) * packet f (n + 1) (Fin.cons z X) ^ 2 =
          (U n X * f z ^ 2 + ∑ i, pairV v L m z (X i) * f z ^ 2) * packet f n X ^ 2 := by
        unfold U
        rw [energy_cons, packet_cons, mul_pow, ← Finset.sum_mul]; ring
      simp_rw [he]
      rw [integral_mul_const, integral_add ((hf.tame.isBdd.sq.integrableOn_cell hL).const_mul _)
        (hcross X), integral_const_mul, hf.norm, mul_one, add_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [integral_finsetSum _ (fun i _ =>
        ((bounded_pair hv.measurable L m (X i)).mul hf.tame.isBdd.sq).integrableOn_cell hL)]
      refine (Finset.sum_le_sum fun i _ => pair_average hv ht hρ hL m hf (X i)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_cells_cons (hI (n + 1))]
    have hright := ((packet_tame hf n).isBdd.sq.integrableOn_cells hL).const_mul ((n : ℝ) * C)
    have hleft := (integrableOn_prod (hI (n + 1))).integral_prod_left
    refine (integral_mono hleft ((hI n).add hright) hy).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hI n) hright, integral_const_mul, packet_norm hL hf, mul_one, Nat.cast_succ]
    exact (add_le_add ih (le_refl _)).trans_eq (by unfold C; ring)

theorem packet_cost {v : Space → ℝ≥0∞} (hv : IsRepulsive v) (ht : strength v ≤ 16/ρ)
    (hρ : 0 < ρ) (hL : 0 < L) (m : ℕ) (hf : IsOrbital L f M e) (n : ℕ) :
    formEnergy L (energy v L m) (packet f n) ≤
      n * e + (n : ℝ) * (n - 1) / 2 * (1 / ρ * M * 16) := by
  have hp := packet_tame hf n
  have he := isBdd_of_isPotential (isPotential_energy hv.measurable L m n)
  rw [formEnergy, integral_add (hp.isBdd_gradSq.integrableOn_cells hL)
    ((he.mul hp.isBdd.sq).integrableOn_cells hL)]
  exact add_le_add (packet_kinetic hL hf n) (packet_potential hv ht hρ hL m hf n)

/-- Splitting two groups of particles with no cross interaction. -/
theorem energy_groups {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : Space → ℝ≥0∞) (L : ℝ) (m : ℕ) {X : ι ⊕ κ → Space}
    (h : ∀ i j, pairValue v L (X (.inl i) - X (.inr j)) = 0) :
    energy v L m X = energy v L m (X ∘ Sum.inl) + energy v L m (X ∘ Sum.inr) := by
  have h' (i : ι) (j : κ) : pairValue v L (X (.inr j) - X (.inl i)) = 0 := by
    rw [← pairValue_neg, neg_sub]; exact h _ _
  simp [energy, Fintype.sum_sum_type, h, h', mul_add]

end Bulk.Shortage
