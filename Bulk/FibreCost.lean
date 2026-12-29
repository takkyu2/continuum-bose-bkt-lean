module

public import Bulk.FibreIntegrate

/-! # A midpoint error relative to the chosen winding sector -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


variable {V : Type} [Fintype V] [DecidableEq V] {s : V → Set Space}
  {G R : Cover (n+1)} {U : Fin (n+1) → Cover (n+1)} {c₀ : ℝ≥0∞} {F : Perm (Fin (n+1)) → ℝ}


theorem kernel (hf : Estimate F k a) (hs : Partition (box L) s)
    (hL : 0 < L) (hg : Invariant G) (hgs : star G = G) (hus : ∀ i, star (U i) = U i)
    (hgp : Periodic L G) (hup : ∀ i, Periodic L (U i)) (he : Envelope s G U c₀)
    (hd : ∀ i, Dominates G (U i) c₀) (w : Wind) (q : ℕ) {b e M : ℝ≥0∞}
    (h : ∀ i, mass L 0 (dyadicPow (q+3) (U i)) ≤ b ^ (2^(q+1)) * mass L 0 (dyadicPow (q+3) G))
    (ht : mass L 0 (dyadicPow (q+3) G) ≠ ⊤) (hc : (c₀^2)^2 * b ≤ e^2 + 1)
    (hp : mass L 0 (dyadicPow (q+3) G) ≤ M * mass L w (dyadicPow (q+3) G)) :
    k * moment F (slice L (dyadicPow (q+3) G) w) +
      3 * ((n+1:ℕ):ℝ≥0∞) * mass L w (dyadicPow (q+3) G) ≤
      (ENNReal.ofReal a + Fintype.card V + 3 * ((n+1:ℕ):ℝ≥0∞) * (1+e*M)) *
        mass L w (dyadicPow (q+3) G) := by
  have hi (i) := (charge hL hgp (hup i) hg hgs (hus i) q w (hd i) (h i) ht hc).trans
    (add_le_add le_rfl (mul_le_mul_right hp _))
  refine (integrate hf hs hL hg hgs hus hgp hup he w (q+1)).trans
    ((add_le_add le_rfl (mul_le_mul_right (sum_le_sum (s:=univ) (fun i _ => hi i)) _)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma exact_dom (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hη : 0 < η) (i : Fin (n+1)) :
    Dominates (exactHeat hv hL ht (n+1)) (widen hv hL ht (1+η) i) (ENNReal.ofReal (cost η)) := by
  intro X Y
  have h : ∀ _ : Unit, ∀ y ∈ ({X i} : Set Space), ∀ z ∈ ({X i} : Set Space), ‖y-z‖ ≤ η*Real.sqrt t := by
    intro _ y hy z hz
    rw [Set.mem_singleton_iff.mp hy,Set.mem_singleton_iff.mp hz,sub_self,norm_zero]
    positivity
  exact exact_envelope (s:=fun _ : Unit => {X i}) hv hL ht hη n h () i X X
    (Set.mem_singleton _) (Set.mem_singleton _) (fun _ _ => rfl) Y

end Bulk.Half.Fibre
