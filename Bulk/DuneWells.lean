module

public import Bulk.DuneSetup
public import Bulk.BasinNegative
public import Bulk.DuneSlab

/-! # A uniform ball radius and an arbitrary dominating position test -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ} {f : Space → ℝ}

def wells (L R : ℝ) (O : Fin m → Space) (p : Space) :=
  ∑ j, (disk L R (O j) p).toReal

lemma wells_meas (L R : ℝ) (O : Fin m → Space) : Measurable (wells L R O) := by
  unfold wells
  exact Finset.measurable_sum _ fun j _ => (show Measurable (disk L R (O j)) from
    inner_meas _ _ measurable_const measurable_id).ennreal_toReal

lemma wells_per (L R : ℝ) (O : Fin m → Space) (p : Space) (u : Fin 3 → ℤ) :
    wells L R O (p+period L u) = wells L R O p :=
  sum_congr rfl fun i _ => congrArg ENNReal.toReal (disk_per _ _ _ _ _)

lemma wells_nn (L R : ℝ) (O : Fin m → Space) (p : Space) :
    0 ≤ wells L R O p := sum_nonneg fun i _ => ENNReal.toReal_nonneg

lemma wells_floor (hs : s ≤ R) (L : ℝ) (O : Fin m → Space) (p : Space) :
    ∑ j, disk L s (O j) p ≤ ENNReal.ofReal (wells L R O p) := by
  rw [wells,ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  refine sum_le_sum fun i _ => ?_
  by_cases he : Shoal.Inside L s (O i) p
  · have he' : Shoal.Inside L R (O i) p := lt_of_lt_of_le he hs
    simp [disk,he,he']
  simp [disk,he]

lemma dominate (ha : 0 < a) (v : Space → ℝ≥0∞) (L T R : ℝ) (N : ℕ)
    (O : Fin m → Space) (hf : ∀ p, wells L R O p ≤ f p) :
    Current.laplace v L T (-a) f N ≤ Current.laplace v L T (-a) (wells L R O) N := by
  refine mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _) _
  exact mul_le_mul_of_nonpos_left (sum_le_sum fun i _ => hf (P i)) (by linarith)

lemma room (hd : 0 < d) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, d*L^3/2 ≤ N → 4 ≤ N ∧ 2*k ≤ N := by
  have h := tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0) (α:=ℝ)
  filter_upwards [h.eventually (eventually_ge_atTop ((8+4*k)/d))] with L hL
  intro N hn
  have hh := (div_le_iff₀ hd).mp hL
  exact ⟨by exact_mod_cast (show (4:ℝ) ≤ N by linarith [Nat.cast_nonneg (α:=ℝ) k]),
    by exact_mod_cast (show 2*(k:ℝ) ≤ N by linarith)⟩

end Bulk.Dune
