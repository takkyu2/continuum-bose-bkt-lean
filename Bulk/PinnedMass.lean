module

public import Bulk.PinnedChain

/-! # Dominated winding sums with the permutation still recorded -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Filter Topology
variable {v : Space → ℝ≥0∞} {L t : ℝ} {D : Event} {K : Tag.Kernel n}

def ticket (D : Event) (u : Images n) : ℝ := if (∑ i, u i) ∈ D then 1 else 0

lemma ticket_nn (D : Event) (u : Images n) : 0 ≤ ticket D u := by
  unfold ticket;split <;> simp

lemma ticket_one (D : Event) (u : Images n) : ticket D u ≤ 1 := by
  unfold ticket;split <;> simp

lemma keep_real (D : Event) (u : Images n) : keep D u = ENNReal.ofReal (ticket D u) := by
  unfold keep ticket
  split <;> simp

lemma ticket_limit (D : Event) (n : ℕ) : IsWeight (ticket D (n := n)) := by
  refine ⟨1,zero_le_one,fun u => ?_⟩
  rw [one_mul,abs_of_nonneg (ticket_nn D u)]
  exact (ticket_one D u).trans (one_le_windFactor u)

def weight (D : Event) (L : ℝ) (K : Tag.Kernel n) (π : Perm (Fin n)) : ℝ :=
  ∑' u, ticket D u * shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L K u

def mass (D : Event) (L : ℝ) (K : Tag.Kernel n) (F : Perm (Fin n) → ℝ) : ℝ :=
  ∑ π, F π * weight D L K π

lemma weight_nn (D : Event) (L : ℝ) (hK : IsDominated t K) (π : Perm (Fin n)) :
    0 ≤ weight D L K π := tsum_nonneg fun u =>
  mul_nonneg (ticket_nn D u) (shiftTrace_nonneg hK u)

lemma mass_nn (D : Event) (L : ℝ) (hK : IsDominated t K) {F : Perm (Fin n) → ℝ}
    (hF : ∀ π, 0 ≤ F π) : 0 ≤ mass D L K F :=
  Finset.sum_nonneg fun π _ => mul_nonneg (hF π) (weight_nn D L hK π)

lemma tends (D : Event) (hL : 0 < L) (ht : 0 < t) (F : Perm (Fin n) → ℝ)
    {Ks : ℕ → Tag.Kernel n} (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => mass D L (Ks k) F) atTop (𝓝 (mass D L K F)) := by
  have := isFiniteMeasure_cellVol hL n
  exact tendsto_finsetSum _ fun π _ => Tendsto.const_mul _
    ((isFrame_closed hL n π).tendsto_tsum hL ht (ticket_limit D n) hK hlim)

def value (D : Event) (v : Space → ℝ≥0∞) (L T : ℝ) (F : Perm (Fin n) → ℝ) : ℝ :=
  boseMean v L T n (fun π u => F π * ticket D u)

lemma value_eq (D : Event) (v : Space → ℝ≥0∞) (L T : ℝ) (F : Perm (Fin n) → ℝ) :
    value D v L T F = (n ! : ℝ)⁻¹ * mass D L (planeKernel (ι := Fin n) v L (1/T)) F /
      (partitionFunction v L T n 0).re := by
  unfold value boseMean mass weight
  simp_rw [mul_assoc,tsum_mul_left]
  rfl

end Bulk.Pinned
