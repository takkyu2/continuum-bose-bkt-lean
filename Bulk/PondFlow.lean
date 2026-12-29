module

public import Bulk.PondStep

/-! # Summing the costs at the row where the marked neighbour leaves -/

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

def lost (v : Space → ℝ≥0∞) (L t : ℝ) (W : Weight) (F : Space → ℝ≥0∞)
    (n : ℕ) (q z : Space) := F z * openEnd v L t (W n) z q

def flow (v : Space → ℝ≥0∞) (L t : ℝ) (W : Weight) (F : Space → ℝ≥0∞)
    (n k : ℕ) (p q : Space) :=
  ∑ i ∈ range k, drive L t (lost v L t W F (n+(k-(i+1))) q) (i+1) p

lemma lost_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hF : Measurable F) (n : ℕ) (q : Space) :
    Measurable (lost v L t W F n q) := by
  exact hF.mul (open_meas hv hL ht (Z:=fun _ : Space => W n)
    ((hw.meas n).comp measurable_snd) measurable_id measurable_const)

lemma flow_step (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hF : Measurable F) (n k : ℕ) (p q : Space) :
    flow v L t W F n (k+1) p q =
    ∫⁻ y in cell L, hop L t p y * (lost v L t W F (n+k) q y + flow v L t W F n k y q) := by
  have hm := lost_meas hv hL ht hw hF
  simp only [flow,mul_add,mul_sum]
  have ha : Measurable (fun z => hop L t p z * lost v L t W F (n+k) q z) :=
    Measurable.mul (by fun_prop) (hm _ q)
  have hh (i : ℕ) : Measurable (fun z => hop L t p z *
      drive L t (lost v L t W F (n+(k-(i+1))) q) (i+1) z) :=
    Measurable.mul (by fun_prop) (drive_meas L t (hm _ q) (i+1))
  rw [sum_range_succ',lintegral_add_left ha,lintegral_finsetSum _ (fun i _ => hh i),Nat.zero_add,
    Nat.add_sub_cancel,add_comm]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
  · exact drive_step hL ht (hm _ _) 0 p
  rw [Nat.add_sub_add_right]
  exact drive_step hL ht (hm _ _) _ _

end Bulk.Pond
