module

public import Bulk.SurfJoin
public import Bulk.SurfRenew

/-! # Weight of a single cycle in the modified free gas -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surf
open MeasureTheory Finset Kernel Limit
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}

open LoopBounds BoseGas2D.Gas
open BoseGas2D.Gas.LoopBounds (lintegral_loop)

def regular (L t : ℝ) (k : ℕ) := pheat L (k*t) 0 * V L

lemma single_loop (hL : 0 < L) (ht : 0 < t) (hs : 0 ≤ s) (hk : 1 ≤ k) :
    loop L (link L t (bonus s)) k = regular L t k + bonus (k*s) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hu := lintegral_loop (ν:=Half.box L) (M:=fun _ _ => link L t (bonus s))
    (fun _ => (link_meas L t (bonus s)).comp measurable_snd) (E:=fun _ => 1) measurable_const k
  simp only [one_mul,tilted_steps hL ht hs] at hu
  unfold loop
  refine hu.trans ?_
  simp only [link,sub_self,Half.box]
  rw [setLIntegral_const,Unfold.volume_cell hL,add_mul,mul_assoc,
    ENNReal.inv_mul_cancel (V_ne hL) (V_fin L),mul_one,add_comm]
  rfl

def ideal (L t s : ℝ) (n : ℕ) := canon L (link L t (bonus s)) n

lemma renewal (hL : 0 < L) (ht : 0 < t) (hs : 0 ≤ s) (n : ℕ) :
    (n:ℝ≥0∞) * ideal L t s n =
      ∑ k ∈ Icc 1 n, (regular L t k + bonus (k*s)) * ideal L t s (n-k) := by
  rw [ideal,recurse (link_meas _ _ _)]
  exact sum_congr rfl fun k hk => by rw [single_loop hL ht hs (mem_Icc.mp hk).1];rfl

end Bulk.Surf
