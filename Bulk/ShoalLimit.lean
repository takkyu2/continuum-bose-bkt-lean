module

public import Bulk.ShoalMesh

/-! # Removing the grid in the local gain estimate -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Shoal
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Filter Topology Cut
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D A R : ℝ} {n m j k : ℕ}
    {P Q : Vec Space n} {S : Finset (Fin n)} {p q y o : Space} {I : Finset (Fin j)}

def Savings (v : Space → ℝ≥0∞) (L D t a b : ℝ) (o : Space) (S : Finset (Fin (n+1))) :=
  ∀ P Q, ENNReal.ofReal (1+a) * (S.card * lifted v L t P Q) ≤
    ∑ i ∈ S, toll D t (ENNReal.ofReal b) o (P i) (Q i) * planeFree v L t P Q i

lemma Savings.weaken {S : Finset (Fin (n+1))} (h : Savings v L D t a b o S) {a' b' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') :
    Savings v L D t a' b' o S := by
  intro P Q
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ha)) _).trans
    ((h P Q).trans (sum_le_sum fun i _ => ?_))
  exact mul_le_mul_left (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)) _

lemma small_gain (hv : IsRepulsive v) (hc : Cover v A) (hi : 0 < strength v)
    (hr : ∀ x, R < ‖x‖ → v x = 0) (hL : 0 < L) (hD : 0 < D) (ht : 1 ≤ t)
    (hk : 0 < k) (hs : L / k ≤ √t) (o : Space)
    (S : Finset (Fin (n+1))) (hS : 2*capacity L D k ≤ S.card) :
    Savings v L D t (rate v A R / √t) (score v A R / √t) o S := by
  intro P Q
  have hl {b : ℕ} (X Y : Vec Space b) :
      Tendsto (fun m => steps v L (mesh t m) (cutoff hv hL) (4*m+3) X Y)
        atTop (𝓝 (lifted v L t X Y)) :=
    (limit_steps hv hL (zero_lt_one.trans_le ht) X Y).comp finer
  unfold planeFree
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hl P Q)
      (Or.inr (ENNReal.natCast_ne_top _))) (Or.inr ENNReal.ofReal_ne_top))
    (tendsto_finsetSum _ (fun i _ => ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul (hl (rest i P) (rest i Q))
        (Or.inr (walk_fin _ _ _))) (Or.inr (toll_fin _ _ ENNReal.ofReal_ne_top _ _ _)))) ?_
  exact (mesh_small t).mono (fun m hm => mesh_local hv hc hi hr hL hD ht hk hs o P Q S hS m hm)

end Bulk.Shoal
