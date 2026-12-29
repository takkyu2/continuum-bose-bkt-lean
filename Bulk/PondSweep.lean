module

public import Bulk.PondFlow

/-! # Three contributions to a tilted local density -/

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

def sweep (v : Space → ℝ≥0∞) (L t : ℝ) (W D : Weight) (F : Space → ℝ≥0∞)
    (V : ℝ≥0∞) (n k : ℕ) (p q : Space) :=
  turns L t k p q * V + flow v L t W F n k p q +
    drive L t (fun z => openEnd v L t (watch W D n) z q) k p

lemma sweep_step (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hd : Visit D F) (hF : Measurable F)
    (V : ℝ≥0∞) (n k : ℕ) (p q : Space) :
    sweep v L t W D F V n (k+1) p q =
    hop L t p q * V + ∫⁻ y in cell L, hop L t p y *
      (sweep v L t W D F V n k y q + lost v L t W F (n+k) q y) := by
  have hm : Measurable (watch W D n) := (hw.meas n).mul (hd.meas n)
  have hh : Measurable (fun z => openEnd v L t (watch W D n) z q) :=
    open_meas hv hL ht (Z:=fun _ : Space => watch W D n)
      (hm.comp measurable_snd) measurable_id measurable_const
  have he : Measurable (fun z => hop L t p z * turns L t k z q) := by
    unfold turns; fun_prop
  have ha : Measurable (fun z => hop L t p z *
      drive L t (fun z => openEnd v L t (watch W D n) z q) k z) :=
    Measurable.mul (by fun_prop) (drive_meas L t hh k)
  rw [sweep,turns_step hL ht,flow_step hv hL ht hw hF,drive_step hL ht hh,
    add_mul,add_assoc,add_assoc,← lintegral_mul_const _ he,
    ← lintegral_add_right _ ha,← lintegral_add_left (he.mul_const V)]
  refine congrArg (_ + ·) (lintegral_congr fun y => ?_)
  unfold sweep;ring

lemma iterate (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hd : Visit D F) (hF : Measurable F) (hu : 1 ≤ U) (hU : U ≠ ∞)
    (n k : ℕ) (p q : Space) (hV : ∀ j, n ≤ j → j ≤ n+k → mass v L t (W j) ≤ V) :
    openEnd v L t (watch W D (n+k)) p q ≤ U^k * sweep v L t W D F V n k p q := by
  induction k generalizing p with
  | zero => simp [sweep,flow,turns,drive]
  | succ k ih =>
    rw [← Nat.add_assoc]
    refine (visit_step hv hL ht hw hd _ _ _).trans ?_
    rw [sweep_step hv hL ht hw hd hF,mul_add (U^_),← lintegral_const_mul' _ _ (by finiteness :
      U^(k+1) ≠ ∞)]
    refine add_le_add ?_ (lintegral_mono fun y => ?_)
    · exact le_trans (mul_le_mul_right (hV _ (by omega) (by omega)) _)
        ((one_mul _).symm.trans_le (mul_le_mul_left (one_le_pow₀ hu) _))
    have hi := ih y (fun j hj hk => hV j hj (by omega))
    have he : lost v L t W F (n+k) q y ≤ U^k * lost v L t W F (n+k) q y :=
      (one_mul _).symm.trans_le (mul_le_mul_left (one_le_pow₀ hu) _)
    refine (mul_le_mul_right (mul_le_mul_right (add_le_add hi he) _) _).trans_eq ?_
    ring

end Bulk.Pond
