module

public import Bulk.PinnedBound
public import Bulk.LimitLower

/-! # Event inequalities need only hold above a fixed interaction cutoff -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

variable {L a c : ℝ} {v : Space → ℝ≥0∞}

theorem physical_from (m₀ : ℕ) (E : Event) (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : ∀ m : ℕ, m₀ ≤ m → ∃ p₀ : ℕ, ∀ P ≥ p₀,
      bound E L (gridKernel (ι := Fin n) (energy v L m)
        (1/T/(((2^P-1:ℕ):ℝ)+1)) (2^P-1)) a c) :
    bound E L (planeKernel (ι := Fin n) v L (1/T)) a c := by
  have ht := one_div_pos.mpr hT
  refine sub_nonneg.mp (LimitLower.nonneg_of_dyadic_from m₀ hv.measurable L ht
    (F := fun K : Tag.Kernel n => mass E L K longest + mass Set.univ L K (fun _ => 1)*c -
      mass E L K (fun _ => 1)*a) ?_ ?_)
  · intro Ks K hK hl
    exact ((tends E hL ht longest hK hl).add
      ((tends Set.univ hL ht (fun _ => 1) hK hl).mul_const _)).sub
      ((tends E hL ht (fun _ => 1) hK hl).mul_const _)
  intro m hm
  obtain ⟨p₀,hp₀⟩ := h m hm
  exact ⟨p₀,fun P hP => sub_nonneg.mpr (hp₀ P hP)⟩

end Bulk.Pinned
