module

public import Bulk.FluxBase

/-! # A dominating kernel before summing the winding vectors -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}

variable {G : Cover n}

def loose (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (n : ℕ) : Cover (n+1) :=
  ⟨fun X Y => ENNReal.ofReal (Bulk.heat (r*t) (Y 0-X 0)) *
    (exactHeat hv hL ht n).1 (drop X) (drop Y),
    (show Measurable fun p : (Fin (n+1) → Space) × (Fin (n+1) → Space) =>
      ENNReal.ofReal (Bulk.heat (r*t) (p.2 0 - p.1 0)) by fun_prop).mul
      ((exactHeat hv hL ht n).measurable_comp (measurable_drop.comp measurable_fst)
        (measurable_drop.comp measurable_snd))⟩

lemma loose_periodic (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    Periodic L (loose hv hL ht r n) := by
  intro u X Y
  have h (P) : drop (addLift L u P) = addLift L (u ∘ Fin.succ) (drop P) := rfl
  simp only [loose,h,heat_periodic hv hL ht n (u ∘ Fin.succ)]
  simp only [addLift,add_sub_add_right_eq_sub]

lemma loose_star (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    star (loose hv hL ht r n) = loose hv hL ht r n := by
  refine Ker.ext fun X Y => ?_
  rw [star_apply]
  simp only [loose,← star_apply (exactHeat hv hL ht n) (drop X) (drop Y),exact_star]
  rw [Bulk.heat,Bulk.heat,norm_sub_rev]

lemma wrap_loose (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (n : ℕ) :
    wrap L (loose hv hL ht r n) = wide hv hL ht r n := by
  refine Ker.ext fun X Y => ?_
  rw [wide_val,LoopBounds.pheat,heat_sum]
  unfold wrap
  simp only [loose,exactHeat]
  rw [← (Fin.consEquiv fun _ => Wind).tsum_eq,tsum_prod',← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,drop,Function.comp_def,addLift,
    Fin.cons_zero,Fin.cons_succ,add_sub_right_comm]

def widen (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (i : Fin (n+1)) :=
  relabel (swap 0 i) (loose hv hL ht r n)

lemma Periodic.relabel (hg : Periodic L G) (π : Perm (Fin n)) :
    Periodic L (Half.relabel π G) :=
  fun u X Y => hg (u ∘ π) (X ∘ π) (Y ∘ π)

lemma wrap_relabel (L : ℝ) (G : Cover n) (π : Perm (Fin n)) :
    wrap L (relabel π G) = relabel π (wrap L G) := by
  refine Ker.ext fun X Y => ?_
  rw [relabel_val]
  simp only [wrap,relabel_val]
  rw [← (Equiv.arrowCongr π.symm (Equiv.refl Wind)).tsum_eq
    (fun u => G.1 (X ∘ π) (addLift L u (Y ∘ π)))]
  rfl

lemma widen_star (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (r : ℝ) (i : Fin (n+1)) :
    star (widen hv hL ht r i) = widen hv hL ht r i := by
  change relabel (swap 0 i) (star (loose hv hL ht r n)) = _
  rw [loose_star]
  rfl

lemma exact_envelope {V : Type} {s : V → Set Space}
    (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hη : 0 < η) (n : ℕ)
    (hd : ∀ a, ∀ y ∈ s a, ∀ z ∈ s a, ‖y-z‖ ≤ η*Real.sqrt t) :
    Envelope s (exactHeat hv hL ht (n+1)) (widen hv hL ht (1+η))
      (ENNReal.ofReal (cost η)) := by
  intro a i Y Z hy hz hk X
  have hp : drop (Y ∘ swap 0 i) = drop (Z ∘ swap 0 i) := by
    funext k
    apply hk
    exact fun h => (Fin.succ_ne_zero k) ((swap 0 i).injective (h.trans (swap_apply_left 0 i).symm))
  rw [← heat_invariant hv hL ht _ (swap 0 i) Y X]
  refine (plane_drop hv hL ht (Y ∘ swap 0 i) (X ∘ swap 0 i)).trans ?_
  rw [widen,relabel_val]
  simp only [loose,hp,Function.comp_apply,swap_apply_left,← mul_assoc]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_mul (cost_pos hη).le]
  have h := shift_bound ht hη (hd a _ hy _ hz) (X i-Y i)
  rw [show X i-Y i+(Y i-Z i) = X i-Z i by abel] at h
  exact ENNReal.ofReal_le_ofReal h

end Bulk.Half.Flux
