module

public import Bulk.ShoalRelay
public import Bulk.FluxBase

/-! # The bridge convolution including all other particles -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

lemma lift_free (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (P Q : Vec Space (n+1)) (i : Fin (n+1)) : lifted v L t P Q ≤ planeFree v L t P Q i := by
  let σ := swap (0 : Fin (n+1)) i
  have he (X : Vec Space (n+1)) : Cut.move L ⟨σ,0⟩ X = X ∘ σ := by
    funext j; simp [Cut.move,Unfold.period_zero]
  have hh := (lifted_invariant hv hL ht).inv ⟨σ,0⟩ P Q
  rw [he,he] at hh
  rw [← hh]
  simpa only [σ,Function.comp_apply,swap_apply_left,planeFree,walk,Bay.rest] using
    plane_drop hv hL ht (P ∘ σ) (Q ∘ σ)

def segment (v : Space → ℝ≥0∞) (L D t : ℝ) (b : ℝ≥0∞) (o : Space)
    (P Q : Vec Space (n+1)) (i : Fin (n+1)) (Z : Vec Space (n+1)) :=
  relay D t b o (P i) (Q i) (Z i) * (planeFree v L t P Z i * planeFree v L t Z Q i)

lemma segment_fact (v : Space → ℝ≥0∞) (L D t : ℝ) (b : ℝ≥0∞) (o : Space)
    (P Q : Vec Space (n+1)) (i : Fin (n+1)) (Z : Vec Space (n+1)) :
    segment v L D t b o P Q i Z = (relay D t b o (P i) (Q i) (Z i) *
      (walk t (P i) (Z i) * walk t (Z i) (Q i))) *
        (lifted v L t (Bay.rest i P) (Bay.rest i Z) * lifted v L t (Bay.rest i Z) (Bay.rest i Q)) := by
  unfold segment planeFree; ring

lemma segment_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (b : ℝ≥0∞)
    (D : ℝ) (o : Space) (P Q : Vec Space (n+1)) (i : Fin (n+1)) :
    Measurable (segment v L D t b o P Q i) := by
  have hz : Measurable (Bay.rest (D:=Space) i) := by unfold Bay.rest drop;fun_prop
  let G := Flux.exactHeat hv hL ht n
  simp_rw [show segment v L D t b o P Q i = _ from funext (segment_fact v L D t b o P Q i)]
  exact ((relay_meas _ _ _ _ _ _ |>.comp (measurable_pi_apply i)).mul
    (show Measurable (fun Z : Vec Space (n+1) => walk t (P i) (Z i) * walk t (Z i) (Q i))
      by unfold walk;fun_prop)).mul
    ((G.measurable_comp measurable_const hz).mul (G.measurable_comp hz measurable_const))

theorem segment_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hD : 0 < D)
    (b : ℝ≥0∞) (o : Space) (P Q : Vec Space (n+1)) (i : Fin (n+1)) :
    (∫⁻ Z, segment v L D t b o P Q i Z) ≤
      toll D (2*t) (2*b) o (P i) (Q i) * planeFree v L (2*t) P Q i := by
  let f := fun y => relay D t b o (P i) (Q i) y * (walk t (P i) y * walk t y (Q i))
  let G := Flux.exactHeat hv hL ht n
  let g := fun Z => G.1 (Bay.rest i P) Z * G.1 Z (Bay.rest i Q)
  have hf : Measurable f :=
    (relay_meas _ _ _ _ _ _).mul (by unfold walk;fun_prop)
  have hg : Measurable g := (G.measurable_comp measurable_const measurable_id).mul
    (G.measurable_comp measurable_id measurable_const)
  rw [volume_pi,← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
  refine le_trans (le_of_eq (Eq.trans ?_ (int_split volume hf hg))) ?_
  · refine lintegral_congr fun Z => ?_
    rw [segment_fact,show Bay.rest i (Z ∘ swap 0 i) = drop Z by funext j; simp [Bay.rest,drop]]
    simp only [Function.comp_apply,swap_apply_right]
    rfl
  rw [planeFree,lifted_join hv hL ht,← mul_assoc]
  exact mul_le_mul_left (relay_walk ht hD b o (P i) (Q i)) _

end Bulk.Shoal
