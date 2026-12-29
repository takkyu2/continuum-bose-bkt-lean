module

public import Bulk.BayScale

/-! # Uniform gain on the mesh for a positive fraction of the labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}
variable {R : ℝ} {I : Finset (Fin j)} {G H : Tests j} {U : Fin j → Space → ℝ}
open Half
variable {P Q : Vec Space n} {S : Finset (Fin n)}

def mesh (t : ℝ) (m : ℕ) := t/(((4*m+3:ℕ):ℝ)+1)

lemma finer : Tendsto (fun m : ℕ => 4*m+3) atTop atTop :=
  tendsto_atTop_mono (f:=fun m : ℕ => m) (by intro m; omega) tendsto_id

lemma mesh_pos (ht : 0 < t) (m : ℕ) : 0 < mesh t m := by unfold mesh; positivity

lemma mesh_time (t : ℝ) (m : ℕ) : duration (mesh t m) (4*m+3) = t := by
  rw [duration,mesh,mul_div_cancel₀ _ (by positivity)]

lemma mesh_small (t : ℝ) : ∀ᶠ m : ℕ in atTop, mesh t m ≤ 1 :=
  ((Trotter.tendsto_step t).comp finer).eventually (ge_mem_nhds one_pos)

lemma mesh_gain (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (ht : 1 ≤ t)
    (hk : 0 < k) (hs : L / k ≤ √t) (P Q : Vec Space (n+1))
    (S : Finset (Fin (n+1))) (hS : 2*k^3 ≤ S.card) (m : ℕ) (hm : mesh t m ≤ 1) :
    ENNReal.ofReal (1 + rate v A R / √t) *
      (S.card * steps v L (mesh t m) (cutoff hv hL) (4*m+3) P Q) ≤
      ∑ i ∈ S, walk t (P i) (Q i) *
        steps v L (mesh t m) (cutoff hv hL) (4*m+3) (rest i P) (rest i Q) := by
  have hh := mesh_pos (zero_lt_one.trans_le ht) m
  obtain ⟨I,hI,hb⟩ := window hh m
  have he : 4 * ((m+1:ℕ):ℝ) * mesh t m = t := by
    convert mesh_time t m using 1
    unfold duration;push_cast;ring
  have hu := avg_grid hv hc hr hL hh hm (by rwa [mesh_time]) hI hk
    (by rwa [mesh_time]) P Q S hS
  rw [mesh_time,hb] at hu
  obtain ⟨h₁,h₂⟩ := risk_ne v A R t (mesh t m) (m+1)
  apply (ENNReal.mul_le_mul_iff_right h₁ h₂).mp
  refine le_trans ?_ hu
  rw [← mul_assoc]
  refine (mul_le_mul_left (pay hc.pos hi R hh ht _ he) _).trans_eq ?_
  ring

end Bulk.Bay
