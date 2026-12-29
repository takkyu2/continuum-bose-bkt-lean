-- Portions adapted from BoseGas2D.Gas.Cut by Dave Goel, copyright 2026, Apache-2.0.
-- Modified for three-dimensional paths and disjoint time intervals.
module

public import Bulk.Cut
public import Bulk.Scatter
public import Gas.Trace

/-!
# Many disjoint intervals in the Bose trace

We use the same time mesh and the same particle configuration space throughout.
Each block is conditioned on its two endpoints modulo relabellings and lifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Bulk.Block

open Cut
open BoseGas2D.Gas.Block

section Fold

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]
  {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {ℓ : E → ℝ}
  {K M : E → E → ℝ≥0∞}

theorem fold_scatter (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (hℓ : Measurable ℓ) (A : E) :
    c * (∫⁻ y, K A y * ENNReal.ofReal ((ℓ y - ℓ A - orbitMean act K ℓ A y) ^ 2) *
      ∑' g, M y (act g A) ∂μ) = ∫⁻ Y, noise act ℓ K A Y * mass act M Y A ∂ν := by
  have hA := IsInvariantKernel.measurable_right hK.measurable A
  have hm : Measurable fun y => orbitMean act K ℓ A y :=
    (measurable_orbitMean hF.measurable hK.measurable hℓ).comp measurable_prodMk_left
  rw [hF.fold _ ?_]
  · refine lintegral_congr fun Y => ?_
    simp_rw [orbitMean_act hF, hF.tsum_left' hM]
    rw [ENNReal.tsum_mul_right]
    rfl
  · exact (hA.mul (((hℓ.sub_const _).sub hm).pow_const 2).ennreal_ofReal).mul
      (Measurable.tsum fun _ => IsInvariantKernel.measurable_left hM.measurable _)

end Fold

variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

def blockTotal (v : Space → ℝ≥0∞) (L T : ℝ) (m n j r : ℕ) : ℝ≥0∞ :=
  ∫⁻ A in {A : Fin n → Space | ∀ i, A i ∈ cell L}, ∫⁻ y, armsKernel v L T m j r A y *
    ENNReal.ofReal ((cutLevel L y - cutLevel L A -
      orbitMean (move L) (armsKernel v L T m j r) (cutLevel L) A y) ^ 2) *
    ∑' g : Move n, armsKernel v L T m j (j + 1 - r) y (move L g A)

theorem portion_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j r : ℕ) :
    portion (volume.restrict {A : Fin n → Space | ∀ i, A i ∈ cell L}) (j + 1)
      (fun s => mass (move L) (armsKernel v L T m j s))
      (fun s => noise (move L) (cutLevel L) (armsKernel v L T m j s)) r =
      (n ! : ℝ≥0∞) * blockTotal v L T m n j r := by
  rw [blockTotal, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_congr fun A => (fold_scatter (isFold_move hL n)
    (isInvariant_arms hv L hT m j r) (isInvariant_arms hv L hT m j (j + 1 - r))
    (measurable_cutLevel L) A).symm

set_option maxHeartbeats 700000 in
theorem blockTotal_mul (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j r t : ℕ)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hJ : t * r ≤ j) :
    t * blockTotal v L T m n j r ≤ blockTotal v L T m n j (t * r) := by
  have hF := isFold_move hL n
  have hK := fun s => isInvariant_arms (n := n) hv L hT m j s
  have hf : ∀ s (A B : Fin n → Space), mass (move L) (armsKernel v L T m j s) A B ≠ ∞ :=
    fun s A B => tsum_gridKernel_ne_top hv hL (by positivity : 0 < 1 / T / ((j : ℝ) + 1))
      m (s - 1) A B
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top, mul_left_comm,
    ← portion_eq hv hL hT, ← portion_eq hv hL hT]
  refine portion_mul (fun a b ha hb h => portion_add hF.ne_zero hF.ne_top
    (fun s => measurable_mass hF (hK s))
    (fun s => measurable_noise hF (hK s) (measurable_cutLevel L)) ?_ ?_ ha hb h)
    hr ht (by omega)
  · exact fun i k hi hk => mass_chain hF (hK i) (hK k) (arms_comp hv L hT m j hi hk rfl)
  · intro i k hi hk A B
    refine (le_lintegral_add _ _).trans ?_
    exact noise_chain hF (hK i) (hK k) (arms_comp hv L hT m j hi hk rfl) (hf i) (hf k)
      (cutLevel_move hL) A B

theorem blockTotal_le (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j r : ℕ)
    (hr : 1 ≤ r) (hrj : 2 * r ≤ j) :
    blockTotal v L T m n j r ≤ (n ! : ℝ≥0∞) * gridSecond v L T m j n := by
  rw [gridSecond_eq_arms hv hL hT m j r hr hrj]
  refine lintegral_mono fun A => ?_
  exact variance_le (isFold_move hL n) (isInvariant_arms hv L hT m j r)
    (isInvariant_arms hv L hT m j (j + 1 - r)) (measurable_cutLevel L) (cutLevel_move hL)
    (fun X Y => tsum_gridKernel_ne_top hv hL (by positivity : 0 < 1 / T / ((j : ℝ) + 1))
      m (r - 1) X Y) A

/-- Add the conditional variances of `t` disjoint blocks. -/
theorem exists_many (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (m n j r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hrj : 2 * (t * r) ≤ j) :
    ∃ g : (Fin n → Space) → (Fin n → Space) → ℝ, Measurable (Function.uncurry g) ∧
      (∀ A y (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ),
        g A (fun i => y (σ i) + period L (u i)) = g A y) ∧
      t * (∫⁻ A in {A : Fin n → Space | ∀ i, A i ∈ cell L}, ∫⁻ b, restWeight v L T m j r b A *
        ∫⁻ y, middleDensity v L T m j r A b y *
          ENNReal.ofReal ((∑ i, (y i 0 - A i 0) / L - g A y) ^ 2)) ≤
        (n ! : ℝ≥0∞) * gridSecond v L T m j n := by
  have hvm := hv.measurable
  have hF := isFold_move hL n
  have hK := isInvariant_arms (n := n) hvm L hT m j r
  have hg := measurable_orbitMean hF.measurable hK.measurable (measurable_cutLevel L)
  refine ⟨orbitMean (move L) (armsKernel v L T m j r) (cutLevel L), hg,
    fun A y σ u => orbitMean_act hF (cutLevel L) A y ⟨σ, u⟩, ?_⟩
  refine le_trans (le_of_eq (congrArg ((t : ℝ≥0∞) * ·) ?_))
    ((blockTotal_mul hvm hL hT m n j r t hr ht (by omega)).trans
      (blockTotal_le hvm hL hT m n j (t * r) (Nat.mul_pos ht hr) hrj))
  refine lintegral_congr fun A => ?_
  have hsum : ∀ y : Fin n → Space, ∑ i, (y i 0 - A i 0) / L = cutLevel L y - cutLevel L A :=
    fun y => by simp_rw [cutLevel, sub_div, Finset.sum_sub_distrib]
  simp_rw [hsum]
  have hD : Measurable fun y => ENNReal.ofReal ((cutLevel L y - cutLevel L A -
      orbitMean (move L) (armsKernel v L T m j r) (cutLevel L) A y) ^ 2) :=
    ((((measurable_cutLevel L).sub_const _).sub (hg.comp measurable_prodMk_left)).pow_const
      2).ennreal_ofReal
  have hle : r ≤ t * r := Nat.le_mul_of_pos_left r ht
  exact lintegral_rest hvm hT m j r hr (by omega) hD A

end Bulk.Block
