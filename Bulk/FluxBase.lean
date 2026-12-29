module

public import Bulk.HalfFinite

/-! # Kernels on the cover and their winding sums -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Flux
open MeasureTheory RareArms Chessboard Kernel Block Finset
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}


abbrev BoxKer (L : ℝ) := Matrix (box L)
abbrev Cover := Matrix (volume : Measure Space)
abbrev Wind := Fin 3 → ℤ
abbrev Lifts (n : ℕ) := Fin n → Wind
abbrev Test (n : ℕ) := Wind → Perm (Fin n) → ℝ

def addLift (L : ℝ) (u : Lifts n) (X : Fin n → Space) : Fin n → Space :=
  fun i => X i + period L (u i)

lemma addLift_meas (L : ℝ) (u : Lifts n) : Measurable (addLift L u) :=
  Cut.measurable_move L ⟨1,u⟩

def Periodic (L : ℝ) (G : Cover n) : Prop :=
  ∀ u : Lifts n, ∀ X Y, G.1 (addLift L u X) (addLift L u Y) = G.1 X Y

variable {G R : Cover n}
scoped instance (m : ℕ) : Countable (Winding m) :=
  inferInstanceAs (Countable (Lifts m))

lemma Periodic.mul (hg : Periodic L G) (hr : Periodic L R) : Periodic L (G*R) := by
  intro u X Y
  have hm : MeasurePreserving (addLift L u) (confM volume n) (confM volume n) :=
    Cut.measurePreserving_move L ⟨1,u⟩
  have h : Measurable fun Z => G.1 (addLift L u X) Z * R.1 Z (addLift L u Y) :=
    (G.measurable_comp measurable_const measurable_id).mul
      (R.measurable_comp measurable_id measurable_const)
  rw [Chessboard.mul_apply,Chessboard.mul_apply,← hm.lintegral_comp h]
  exact lintegral_congr fun Z => by rw [hg u,hr u]

lemma Periodic.inv (hg : Periodic L G) : Cut.IsInvariantKernel (shift L) G.1 :=
  ⟨G.2,hg⟩

def wrap (L : ℝ) (G : Cover n) : BoxKer L n :=
  ⟨fun X Y => ∑' u : Lifts n, G.1 X (addLift L u Y),
    Measurable.tsum fun u => G.measurable_comp measurable_fst
      ((addLift_meas L u).comp measurable_snd)⟩

lemma wrap_mul (hL : 0 < L) (hg : Periodic L G) (hr : Periodic L R) :
    wrap L (G*R) = wrap L G * wrap L R := by
  refine Ker.ext fun X Y => ?_
  have h := mass_chain (shift_fold hL n) hg.inv hr.inv (Chessboard.mul_apply G R) X Y
  rw [one_mul] at h
  exact h

lemma wrap_pw (hL : 0 < L) (hg : Periodic L G) (k : ℕ) :
    Periodic L (pw G k) ∧ wrap L (pw G k) = pw (wrap L G) k := by
  induction k with
  | zero => exact ⟨hg,rfl⟩
  | succ k ih => exact ⟨hg.mul ih.1,by rw [pw,wrap_mul hL hg ih.1,ih.2,pw]⟩

def exactHeat (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) : Cover n :=
  ⟨lifted v L t,(lifted_invariant hv hL ht).measurable⟩

lemma heat_periodic (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Periodic L (exactHeat hv hL ht n) :=
  fun u => (lifted_invariant hv hL ht).inv ⟨1,u⟩

lemma heat_invariant (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Invariant (exactHeat hv hL ht n) := by
  intro π X Y
  have he (Q : Fin n → Space) : Cut.move L ⟨π,0⟩ Q = Q ∘ π := by
    funext i
    simp [Cut.move,Unfold.period_zero]
  have h := (lifted_invariant hv hL ht).inv ⟨π,0⟩ X Y
  rw [he,he] at h
  exact h

lemma exact_star (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    star (exactHeat hv hL ht n) = exactHeat hv hL ht n :=
  Ker.ext fun X Y => congrArg ENNReal.ofReal (plane_symm hv hL ht Y X)

lemma exact_at (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (n q : ℕ) :
    dyadicPow q (exactHeat hv hL ht n) =
      exactHeat hv hL (show 0 < 2^q*t by positivity) n := by
  induction q generalizing t with
  | zero => simp [dyadicPow]
  | succ q ih =>
    have h : exactHeat hv hL ht n * exactHeat hv hL ht n =
        exactHeat hv hL (show 0 < 2*t by positivity) n :=
      Ker.ext fun X Y => (lifted_join hv hL ht X Y).symm
    rw [dyadicPow,h,ih]
    congr 1
    ring

end Bulk.Half.Flux
