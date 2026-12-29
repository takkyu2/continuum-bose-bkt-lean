module

public import Bulk.CoveLaw

/-! # Unfolding the connected pair at its common endpoint -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Cove
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}

open Half

lemma shifted (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (p y z : Space) (u : Fin 3 → ℤ) :
    lifted v L t (duo p y) (duo (y+period L u) z) =
      lifted v L t (duo p (y+period L u)) (duo (y+period L u) (z+period L u)) := by
  let g : Winding 2 := Multiplicative.ofAdd (duo (0 : Fin 3 → ℤ) u)
  have hg (x y : Space) : Half.shift L g (duo x y) = duo x (y+period L u) := by
    funext i
    fin_cases i
    · change x + period L 0 = x
      rw [period_zero,add_zero]
    rfl
  have he := (shift_inv hv hL ht).inv g (duo p y) (duo (y+period L u) z)
  rwa [hg,hg,eq_comm] at he

lemma peel_cell (hL : 0 < L) (F : Space → Space → Space → ℝ≥0∞)
    (hm : Measurable (fun a : Space × Space × Space => F a.1 a.2.1 a.2.2))
    (hs : ∀ y z u, F y (y+period L u) z =
      F (y+period L u) (y+period L u) (z+period L u)) :
    (∫⁻ y in cell L, ∫⁻ z in cell L, ∑' u, ∑' w,
      F y (y+period L u) (z+period L w)) = ∫⁻ y, ∫⁻ z, F y y z := by
  let G (y a : Space) := ∫⁻ z, F y a z
  have hF (y a : Space) : Measurable (F y a) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hG (u : Fin 3 → ℤ) : Measurable fun y => G y (y+period L u) := by
    unfold G
    apply Measurable.lintegral_prod_right
    exact hm.comp (show Measurable (fun x : Space × Space => (x.1,x.1+period L u,x.2)) by fun_prop)
  have h₀ (y a : Space) (w : Fin 3 → ℤ) :
      Measurable fun z => F y a (z+period L w) := (hF _ _).comp (by fun_prop)
  have he (y : Space) : (∫⁻ z in cell L, ∑' u, ∑' w, F y (y+period L u) (z+period L w)) =
      ∑' u, G y (y+period L u) := by
    rw [lintegral_tsum fun u => (Measurable.tsum (h₀ _ _)).aemeasurable]
    refine tsum_congr fun u => ?_
    rw [lintegral_tsum fun w => (h₀ _ _ w).aemeasurable]
    exact (Unfold.lintegral_plane_eq hL (F y (y+period L u))).symm
  simp_rw [he]
  rw [lintegral_tsum fun u => (hG u).aemeasurable,Unfold.lintegral_plane_eq hL]
  refine tsum_congr fun u => lintegral_congr fun y => ?_
  unfold G
  simp_rw [hs y _ u]
  exact lintegral_add_right_eq_self _ _

theorem unfold_pair (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (p : Space) :
    (∫⁻ y in cell L, ∫⁻ z in cell L, couple hv hL ht p y z) =
      ∫⁻ y, ∫⁻ z, lifted v L t (duo p y) (duo y z) := by
  simp only [couple,pair_sum]
  refine peel_cell hL (fun y a z => lifted v L t (duo p y) (duo a z)) ?_ (shifted hv hL ht p)
  exact Kernel.measurable_two (P := fun w : Space × Space × Space => duo p w.1)
    (Q := fun w => duo w.2.1 w.2.2) (lifted_invariant (n:=2) hv hL ht).measurable
    (by unfold duo; fun_prop) (by unfold duo; fun_prop)

end Bulk.Cove
