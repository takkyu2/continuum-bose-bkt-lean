module

public import Bulk.PondCost

/-! # From the distinguished root to a position statistic -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pond
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {i : Fin n}
    {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {F W : Space → ℝ≥0∞} {U V B K : ℝ≥0∞}
open Lagoon
variable {π : Perm (Fin n)} {u w M H : ℝ≥0∞} {g : Fin n → ℝ≥0∞}
open Current
variable {G J : Law n} {α β γ R E : ℝ≥0∞} {A x r₀ : ℝ} {X Y : Space}
variable {W D : Weight}
variable {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}

def tests (f : Space → ℝ≥0∞) (witness : Space → Weight) (i : Fin (n+1)) (P : Vec Space (n+1)) :=
  f (P i) * witness (P i) n (drop (P ∘ swap 0 i))

lemma tests_meas (h : Screen L a f g near witness B H) (i : Fin (n+1)) :
    Measurable (tests f witness i) := by
  refine Measurable.mul (h.inner.comp (measurable_pi_apply i)) ?_
  have hm : Measurable (fun P : Vec Space (n+1) => (P i,drop (P ∘ swap 0 i))) := by
    unfold drop;fun_prop
  exact (h.joint n).comp hm

lemma rooted (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (n : ℕ) :
    mean L (fun P : Vec Space (n+1) => (∑ i, tests f witness i P) * pay v L t (W (n+1)) P) ≤
      ∫⁻ q in cell L, U * (f q * openEnd v L t (watch W (witness q) n) q q) := by
  have hs (i : Fin (n+1)) (P : Vec Space (n+1)) :
      tests f witness i (P ∘ swap 0 i) = tests f witness 0 P := by
    have he : (P ∘ swap 0 i) ∘ swap 0 i = P := by funext l;simp
    simp [tests,he]
  rw [relabel_all hv hL ht (hw.meas _) (hw.sym _) (tests_meas h) hs]
  refine lintegral_mono fun q => ?_
  have hm : Measurable (fun P : Vec Space n =>
      watch W (witness q) n P * symHeat v L t (put q P) (put q P)) :=
    Measurable.mul ((hw.meas n).mul ((h.hit q).meas n))
      (phys_meas hv hL ht (X:=fun P => put q P) (Y:=fun P => put q P)
        (by fun_prop) (by fun_prop))
  rw [← mul_assoc U,openEnd,← mean_const L _ hm]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  simp only [tests,put_zero,swap_self,Equiv.coe_refl,Function.comp_id,drop_put,pay,watch]
  exact (mul_le_mul_right (mul_le_mul_left (hw.hi P q) _) _).trans_eq (by ring)

lemma screened (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L (k*t) f g near witness B H) (hw : Regular W U)
    (hu : 1 ≤ U) (hU : U ≠ ∞) (hk : 0 < k) (he : α * β = 1) (ha' : α ≠ ∞)
    (hR : (∫⁻ q in cell L, f q) ≤ R)
    (hK : ∀ j ≤ n+k+1, mean L (fun P => probe g P * pay v L t (W j) P) ≤ K)
    (hV : ∀ j ≤ n+k, mass v L t (W j) ≤ V) :
    mean L (fun P : Vec Space (n+k+1) =>
      (∑ i, tests f witness i P) * pay v L t (W (n+k+1)) P) ≤
      bill L t k U V R B H K α β :=
  (rooted hv hL ht h hw _).trans (spend hv hL ht h hw hu hU hk he ha' hR
    (fun j hj => (density_le hv hL ht hw h.outer _).trans (hK _ (by omega))) hV)

end Bulk.Pond
