module

public import Bulk.FugacityProfile
public import Bulk.ThermalMass

/-! # Return to arbitrary temperature with the invariant gas parameter -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fugacity

open Filter Topology Finset Tag AddOne
open scoped ENNReal
variable {x z q D : ℝ}

open Normal
variable {v : Space → ℝ≥0∞} {L T : ℝ} {n : ℕ}

def sample (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ) : Trial :=
  ⟨scaled v (Real.sqrt T),Real.sqrt T*L,n⟩

lemma physical (hx : 0 < x) {P : Trial → Prop} (h : ∀ᶠ p in near x, P p) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ (v : Space → ℝ≥0∞) (L T : ℝ) (n : ℕ), IsRepulsive v → 0 < T →
      K ≤ Real.sqrt T*L → ((n+1:ℕ):ℝ) / L^3 * strength v ^3 ≤ δ →
      |((n+1:ℕ):ℝ) / (Real.sqrt T*L)^3 - x| ≤ δ → P (sample v L T n) := by
  obtain ⟨η,K,hη,hK,hu⟩ := uniform_iff.mp h
  refine ⟨min η (min (x/2) (x/2*η^3)),K,by positivity,hK,?_⟩
  intro v L T n hv ht hl hi hd
  have hb := Real.sqrt_pos.mpr ht
  have hL := pos_of_mul_pos_right ((one_pos.trans_le hK).trans_le hl) hb.le
  refine hu _ (scaled_legal hv hb) hl ?_ (le_min_iff.mp hd).1
  have hg : size n (Real.sqrt T*L) * strength (scaled v (Real.sqrt T))^3 ≤ x/2*η^3 := by
    rw [gas hv hb hL]
    exact (le_min_iff.mp (le_min_iff.mp hi).2).2
  have hρ : x/2 ≤ size n (Real.sqrt T*L) := by
    have hh := (abs_le.mp (le_min_iff.mp (le_min_iff.mp hd).2).1).1
    unfold size
    linarith
  by_contra! h'
  have hc : η^3 < strength (scaled v (Real.sqrt T))^3 := by
    change η < strength (scaled v (Real.sqrt T)) at h'
    gcongr
  exact hg.not_gt ((mul_lt_mul_of_pos_left hc (half_pos hx)).trans_le
    (mul_le_mul_of_nonneg_right hρ (pow_nonneg (strength_nn _) 3)))

lemma sample_ratio (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) :
    (sample v L T n).ratio =
      (partitionFunction v L T n 0).re / (partitionFunction v L T (n+1) 0).re := by
  have hb := Real.sqrt_pos.mpr hT
  have hh := Dilate.partition hb hv (scaled_legal hv hb) (scaled_law hb v) hL hT
  rw [Real.sq_sqrt hT.le,div_self hT.ne'] at hh
  simp only [sample,Trial.ratio,step,partZ,hh]

lemma sample_tag (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) (g : ℕ → ℝ) :
    tagMean (sample v L T n).v (sample v L T n).L 1 (sample v L T n).n g =
      tagMean v L T n g := by
  have hb := Real.sqrt_pos.mpr hT
  have hh := Dilate.average hb hv (scaled_legal hv hb) (scaled_law hb v) hL hT
  rw [Real.sq_sqrt hT.le,div_self hT.ne'] at hh
  unfold tagMean
  exact hh _ _

end Bulk.Fugacity
