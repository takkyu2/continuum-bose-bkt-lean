module

public import Bulk.TwistProduct
public import Bulk.Test

/-! # Combine planar wave estimates at fixed cubic divergence -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Vector



open MeasureTheory Finset Classical BoseGas2D
open scoped ENNReal

variable {n M : ℕ} [NeZero n] {p d : ℝ}

open Bulk.Cubic Layers BoseGas2D.Gas.Phase

def slice (z : Space) (l : Layer n) : Gas.Plane :=
  WithLp.toLp 2 ![if l.1 then z 2 else z 0,z 1]

theorem flux_pack (z : Space) (m : Mask n) (f : Layer n → Planar.Coins n M) :
    Bulk.Phase.flux z (current m (pack n M f)) =
      ∑ l, BoseGas2D.Gas.Phase.flux (slice z l) (Planar.current (restrict m l) (f l)) := by
  rw [Bulk.Phase.flux, ← Equiv.sum_comp (edges n), Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  refine sum_congr rfl fun e _ => ?_
  rw [show edges n (l,e) = edge l e by rfl, current_edge]
  obtain ⟨b,_⟩ := l
  obtain ⟨x,d⟩ := e
  cases b <;> cases d <;> rfl

theorem wave_sum {I : Type} (s : Finset I) (g : I → ℝ) :
    wave (∑ i ∈ s, g i) = ∏ i ∈ s, wave (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [wave_zero]
  | insert i s hi ih => rw [sum_insert hi,wave_add,ih,prod_insert hi]

def cubicDamp (M : ℕ) (z : Space) (m : Mask n) (q : ℝ) : Prop :=
  Contracts (fun l : Coins n M => wave (Bulk.Phase.flux z (current m l)))
    (fun l => divergence (current m l)) q

lemma on_planes (m : Mask n) (z : Space) (v : Layer n → ℝ) (h₀ : ∀ l, 0 ≤ v l)
    (hv : ∀ l, damp M (slice z l) (restrict m l) (v l)) :
    cubicDamp M z m (∏ l, v l) := by
  let F (l : Layer n) (c : Planar.Coins n M) :=
    extend l (Planar.divergence (Planar.current (restrict m l) c))
  let H (l : Layer n) (c : Planar.Coins n M) := ph (slice z l) (restrict m l) c
  have he (l) : Contracts (H l) (F l) (v l) :=
    fun g hg => hv l (g ∘ extend l) (fun d => hg _)
  intro g hg
  rw [← Equiv.sum_comp (pack n M), ← Fintype.card_congr (pack n M)]
  simp only [flux_pack,wave_sum,divergence_pack]
  exact contracts_sum F H v h₀ he univ g hg

end Bulk.Vector
