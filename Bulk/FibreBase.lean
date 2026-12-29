module

public import Bulk.FluxTrace

/-! # Resolving periodic kernels by the sum of the lattice displacements -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Half.Fibre
open MeasureTheory RareArms Chessboard Kernel Block Finset Flux
open scoped ENNReal Nat

variable {n k q : ℕ} {v : Space → ℝ≥0∞} {L t T D a η c r ε : ℝ}
variable {G R U : Cover n}


def pick (w x : Wind) : ℝ≥0∞ := if w = x then 1 else 0

lemma select (w : Wind) (f : Wind → ℝ≥0∞) : ∑' x, f x * pick x w = f w := by
  simp [pick]

def slice (L : ℝ) (G : Cover n) (w : Wind) : BoxKer L n :=
  ⟨fun X Y => ∑' u : Lifts n, G.1 X (addLift L u Y) * pick w (∑ i, u i),
    Measurable.tsum fun u => (G.measurable_comp measurable_fst
      ((addLift_meas L u).comp measurable_snd)).mul_const _⟩

def mass (L : ℝ) (w : Wind) (G : Cover n) := tr (slice L G w)

lemma line_slice (L : ℝ) (G : Cover n) (w : Wind) (π : Perm (Fin n)) (X : Fin n → Space) :
    line (slice L G w) π X = point L G X π (pick w) := rfl

lemma relabel_slice (π : Perm (Fin n)) (w : Wind) :
    slice L (relabel π G) w = relabel π (slice L G w) := by
  refine Ker.ext fun X Y => ?_
  rw [relabel_val]
  simp only [slice,relabel_val]
  rw [← (Equiv.arrowCongr π.symm (Equiv.refl Wind)).tsum_eq
    (fun u => G.1 (X ∘ π) (addLift L u (Y ∘ π)) * pick w (∑ i, u i))]
  refine tsum_congr fun u => ?_
  change _ = G.1 (X ∘ π) (addLift L u Y ∘ π) * pick w (∑ i, u (π i))
  rw [Equiv.sum_comp π u]

lemma inv_slice (hg : Invariant G) (w : Wind) : Invariant (slice L G w) := by
  intro π X Y
  change (relabel π (slice L G w)).1 X Y = _
  rw [← relabel_slice,show relabel π G = G from Ker.ext (hg π)]

lemma per_star (hg : Periodic L G) : Periodic L (star G) :=
  fun u X Y => hg u Y X

lemma star_slice (hg : Periodic L G) (w : Wind) :
    slice L (star G) w = star (slice L G (-w)) := by
  refine Ker.ext fun X Y => ?_
  rw [star_apply]
  simp only [slice,star_apply]
  rw [← (Equiv.neg (Lifts n)).tsum_eq (fun u =>
    G.1 Y (addLift L u X) * pick (-w) (∑ i, u i))]
  refine tsum_congr fun u => ?_
  have h := hg (-u) (addLift L u Y) X
  have e : addLift L (-u) (addLift L u Y) = Y := by
    funext i
    simp [addLift,add_assoc,← Unfold.period_add,Unfold.period_zero]
  rw [e] at h
  simp only [Equiv.neg_apply,Pi.neg_apply,sum_neg_distrib,pick,neg_inj,h]

lemma split (w : Wind) (F H : Lifts n → ℝ≥0∞) :
    (∑' b, H b * ∑' a, F a * pick w ((∑ i, a i) + ∑ i, b i)) =
    ∑' x, (∑' a, F a * pick x (∑ i, a i)) * (∑' b, H b * pick (w-x) (∑ i, b i)) := by
  simp_rw [← ENNReal.tsum_mul_left]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun b => ?_
  simp_rw [← ENNReal.tsum_mul_right]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun a => ?_
  have h (x y : Wind) : w - x = y ↔ w = x + y := by rw [sub_eq_iff_eq_add,add_comm]
  have hh (x : Wind) : F a * pick x (∑ i, a i) * (H b * pick (w-x) (∑ i, b i)) =
      H b * (F a * pick w (x + ∑ i, b i)) * pick x (∑ i, a i) := by
    simp only [pick,h]
    ring
  simp_rw [hh]
  exact (select _ (fun x => H b * (F a * pick w (x + ∑ i, b i)))).symm

end Bulk.Half.Fibre
