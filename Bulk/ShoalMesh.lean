module

public import Bulk.ShoalGrid

/-! # The mesh-independent gain with a displacement error -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def toll (D t : ℝ) (b : ℝ≥0∞) (o p q : Space) := 1 + b * drift D t o p q

lemma toll_fin (D t : ℝ) {b : ℝ≥0∞} (hb : b ≠ ∞) (o p q : Space) :
    toll D t b o p q ≠ ∞ := by
  unfold toll; have := drift_fin D t o p q; finiteness

lemma collect {z a b F : ℝ≥0∞} (h : 1 ≤ a) (he : z ≤ b) :
    a + z * F ≤ a * (1 + b * F) := by
  rw [mul_add,mul_one]
  exact add_le_add le_rfl ((mul_le_mul_left he _).trans (by simpa using mul_le_mul_left h (b*F)))

theorem mesh_local (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (hD : 0 < D) (ht : 1 ≤ t)
    (hk : 0 < k) (hs : L / k ≤ √t) (o : Space) (P Q : Vec Space (n+1))
    (S : Finset (Fin (n+1))) (hS : 2*capacity L D k ≤ S.card) (m : ℕ) (hm : mesh t m ≤ 1) :
    ENNReal.ofReal (1 + rate v A R / √t) *
      (S.card * steps v L (mesh t m) (cutoff hv hL) (4*m+3) P Q) ≤
      ∑ i ∈ S, toll D t (ENNReal.ofReal (score v A R / √t)) o (P i) (Q i) *
        (walk t (P i) (Q i) *
        steps v L (mesh t m) (cutoff hv hL) (4*m+3) (rest i P) (rest i Q)) := by
  have ht' := zero_lt_one.trans_le ht
  have hh := mesh_pos ht' m
  obtain ⟨I,hI,hb⟩ := window hh m
  have he : 4 * ((m+1:ℕ):ℝ) * mesh t m = t := by
    convert mesh_time t m using 1
    unfold duration;push_cast;ring
  have hu := scan_grid hv hc hr hL hD hh hm (by rwa [mesh_time]) hI hk
    (by rwa [mesh_time]) o P Q S hS
  dsimp only at hu
  rw [mesh_time,hb] at hu
  obtain ⟨h₁,h₂⟩ := risk_ne v A R t (mesh t m) (m+1)
  apply (ENNReal.mul_le_mul_iff_right h₁ h₂).mp
  refine le_trans ?_ (hu.trans ?_)
  · rw [← mul_assoc]
    refine (mul_le_mul_left (pay hc.pos hi R hh ht _ he) _).trans_eq ?_
    ring
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc (risk _ _ _ _ _ _)]
  exact mul_le_mul_left (collect (a:=risk v A R t (mesh t m) (m+1)) (le_add_right le_rfl)
    (credit_eq hc.pos hi R hh ht' _ he).le) _

end Bulk.Shoal
