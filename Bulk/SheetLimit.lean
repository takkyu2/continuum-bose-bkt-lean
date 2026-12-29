module

public import Gas.Pass
public import Gas.WindPoint
public import Bulk.SheetTrace

/-! # Pass a bounded cost through the two cutoffs of the gas -/

@[expose] public section
noncomputable section

open Equiv
namespace BoseGas2D.Gas.Sheet

open MeasureTheory Phase Limit Disk
open scoped ENNReal Nat
open Bulk.Roll (Cost fan fan_floor fan_add)
variable {ρ L T : ℝ} {n u : ℕ} {z : Plane} {f : ℝ → ℝ}

lemma extend_cost (hf : Cost (pad z) u f) {v : ℕ} (hv : u ≤ v) : Cost (pad z) v f := by
  refine ⟨hf.meas,hf.nn,hf.cap,?_⟩
  rw [← Nat.sub_add_cancel hv,fan_add]
  exact fan_floor hf.floor _ _

theorem remove_grid (hρ : 1 ≤ ρ) (hL : 0 < L) (hT : 0 < T) (hf : Cost (pad z) u f)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal (1/2:ℝ) * diagonal (disk ρ) L T m (2^p-1) n (fun _ => 1) ≤
        diagonal (disk ρ) L T m (2^p-1) n (fun w => f (projected z w))) :
    1/2 ≤ boseMean ρ L T n (fun _ w => f (projected z w)) := by
  have hv := measurable_disk ρ
  have ht := one_div_pos.mpr hT
  let obs : (Fin n → Fin 2 → ℤ) → ℝ := fun w => f (projected z w)
  have hobs : IsWeight obs := by
    obtain ⟨H,hH,hc⟩ := hf.cap
    refine ⟨H,hH,fun w => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ obs w from hf.nn _)]
    exact (hc _).trans (le_mul_of_one_le_right hH (one_le_windFactor _))
  have h₀ (w) : 0 ≤ obs w := hf.nn _
  let F := fun K => closedSum L n obs K - 1/2 * closedSum L n (fun _ => 1) K
  have hi : 0 ≤ F (planeKernel (disk ρ) L (1/T)) := by
    refine LimitLower.nonneg_of_dyadic hv L ht (F := F) ?_ ?_
    · intro Ks K hK hlim
      have h₁ := tendsto_closedSum hL ht isWeight_one hK hlim
      exact (tendsto_closedSum hL ht hobs hK hlim).sub (h₁.const_mul (1/2))
    intro m hm
    obtain ⟨p₀,hp₀⟩ := h m hm
    refine ⟨p₀, fun p hp => sub_nonneg.mpr ?_⟩
    have hn : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hk := isDominated_gridKernel (ι := Fin n) hv L ht m (2^p-1)
    have hn2 := closedSum_nonneg (L := L) hk (wt := obs) h₀
    refine (ENNReal.ofReal_le_ofReal_iff hn2).mp ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← ENNReal.mul_le_mul_iff_right hn (ENNReal.natCast_ne_top _),
      mul_left_comm (n ! : ℝ≥0∞) (ENNReal.ofReal (1/2:ℝ))]
    have H := hp₀ p hp
    rw [diagonal_eq hv hL hT m _ isWeight_one (fun _ => zero_le_one),
      diagonal_eq hv hL hT m _ hobs h₀] at H
    exact H
  unfold F at hi
  rw [boseMean,le_div_iff₀ (partition_pos hρ hL hT n),partitionFunction_zero hv hL hT,Complex.ofReal_re]
  exact sub_nonneg.mp hi

end BoseGas2D.Gas.Sheet
