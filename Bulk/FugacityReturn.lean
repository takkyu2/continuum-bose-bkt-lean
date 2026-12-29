module

public import Bulk.FugacityGrid
public import Bulk.FugacityLaw

/-! # Two-sided return estimates after both continuum limits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open MeasureTheory Finset Filter Topology Tag LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T D : ℝ} {n m j k i : ℕ}

open Limit
open BoseGas2D.Gas (orbit)

lemma law_transfer (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    {F : Perm (Fin n) → ℝ} {G : Perm (Fin m) → ℝ}
    (hF : ∀ π, 0 ≤ F π) (hG : ∀ π, 0 ≤ G π) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p j : ℕ, ENNReal.ofReal a * Tag.z v L T p j F ≤
      ENNReal.ofReal b * Tag.z v L T p j G) :
    a * mass L (planeKernel v L (1/T)) F ≤ b * mass L (planeKernel v L (1/T)) G := by
  have ht := one_div_pos.mpr hT
  have h₁ {r : ℕ} (H : Perm (Fin r) → ℝ) := tendsto_mass hL ht H
    (fun p => isDominated_boundedKernel hv.measurable L ht p) (tendsto_boundedKernel hv.measurable L ht)
  refine le_of_tendsto_of_tendsto' ((h₁ F).const_mul a) ((h₁ G).const_mul b) (fun p => ?_)
  have h₂ {r : ℕ} (H : Perm (Fin r) → ℝ) := tendsto_mass hL ht H
    (isDominated_gridKernel hv.measurable L ht p) (tendsto_gridKernel_energy hv.measurable L ht p)
  refine le_of_tendsto_of_tendsto' ((h₂ F).const_mul a) ((h₂ G).const_mul b) (fun j => ?_)
  have hh := h p j
  unfold Tag.z at hh
  rw [grid_mass hv.measurable hL hT p j hF,grid_mass hv.measurable hL hT p j hG,
    ← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb
    (mass_nonneg (isDominated_gridKernel hv.measurable L ht p j) hG))).mp hh

lemma returns (hv : IsRepulsive v) (hL : 1 ≤ L) (hD : 0 < D)
    (hn : ((n+1:ℕ):ℝ) ≤ D * L^3) (hi : i ≤ n) :
    corrected D (strength v) (i+1) * (partZ v L (n-i) / partZ v L (n+1)) ≤
        ((n+1:ℕ):ℝ) / L^3 * len v L 1 n (i+1) ∧
    ((n+1:ℕ):ℝ) / L^3 * len v L 1 n (i+1) ≤
        torus L (i+1) * (partZ v L (n-i) / partZ v L (n+1)) := by
  let F := fun π : Perm (Fin (n+1)) => if (orbit π 0).card = i+1 then (1:ℝ) else 0
  let G := fun _ : Perm (Fin (n-i)) => (1:ℝ)
  have hF : ∀ π, 0 ≤ F π := fun π => by unfold F; split <;> norm_num
  have hG : ∀ π, 0 ≤ G π := fun _ => zero_le_one
  have hl := one_pos.trans_le hL
  have h := fun m j => sandwich hv hL hD m j (n-i) (Nat.succ_pos i)
    ((Nat.cast_le.mpr (by omega : n-i ≤ n+1)).trans hn)
  have e (m j : ℕ) : Tag.z v L 1 m j G = torusPart v L 1 m j (n-i) := by
    rw [show G = fun _ => 1 from rfl,z_const hv.measurable one_pos, ENNReal.ofReal_one,one_mul]
  have e' : mass L (planeKernel v L (1/1)) G = partZ v L (n-i) := by
    rw [partZ,partitionFunction_zero hv.measurable hl one_pos,Complex.ofReal_re]
    exact mass_one _
  have hp := corrected_pos (D:=D) (I:=strength v) (Nat.succ_pos i)
  have ht : 0 ≤ torus L (i+1) := ENNReal.toReal_nonneg
  have hz := partZ_pos hv hl (n+1)
  change _ ≤ _ * boseMean _ _ _ _ (fun π _ => F π) ∧
    _ * boseMean _ _ _ _ (fun π _ => F π) ≤ _
  rw [mean_eq]
  change _ ≤ _ * (_ / partZ v L (n+1)) ∧ _ * (_ / partZ v L (n+1)) ≤ _
  constructor
  · have hh := law_transfer hv hl one_pos hG hF (a:=L^3*corrected D (strength v) (i+1))
      (b:=((n+1:ℕ):ℝ)) (by positivity) (by positivity) (fun m j => by
        unfold F
        rw [e, ENNReal.ofReal_natCast,extract hv L one_pos m j hi]
        exact (h m j).1)
    rw [e'] at hh
    field_simp
    linarith
  · have hh := law_transfer hv hl one_pos hF hG (a:=((n+1:ℕ):ℝ)) (b:=L^3*torus L (i+1))
      (by positivity) (by positivity) (fun m j => by
        unfold F
        rw [e, ENNReal.ofReal_natCast,extract hv L one_pos m j hi]
        exact (h m j).2)
    rw [e'] at hh
    field_simp
    linarith

end Bulk.Fugacity
