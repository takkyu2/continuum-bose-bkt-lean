module

public import Bulk.FenBound

/-! # Retaining a close neighbour when the distinguished chain closes -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Returns
open Pond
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

lemma keep_step {W D : Weight} (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hd : Visit D F) (n : ℕ) (p q : Space) :
    openEnd v L t (watch W D (n+1)) p q ≤ hop L t p q * mass v L t (watch W D (n+1)) +
      ∫⁻ y in cell L, hop L t p y * (U * (openEnd v L t (watch W D n) y q +
        F y * openEnd v L t (W n) y q)) := by
  have hm : ∀ n, Measurable (watch W D n) := fun n => (hw.meas n).mul (hd.meas n)
  have hs : Symm (watch W D (n+1)) := by
    intro P σ
    rw [watch,watch,hw.sym _ P σ,hd.sym _ P σ]
  refine (advance hv hL ht (hm _) hs _ _).trans (add_le_add le_rfl ?_)
  refine lintegral_mono fun y => mul_le_mul_right ?_ _
  rw [← open_scalar hv hL ht (hw.meas n),← open_add hv hL ht (hm n),
    ← open_scalar hv hL ht (G:=fun P => watch W D n P + F y * W n P) ((hm n).add ((hw.meas n).const_mul _))]
  refine open_mono _ _ _ _ _ fun P => ?_
  exact (mul_le_mul' (hw.hi P y) (hd.step P y)).trans_eq (by unfold watch;ring)



/-- Closing the walk never erases the requirement on the particles left behind. -/
def closed (v : Space → ℝ≥0∞) (L t : ℝ) (W D : Weight) (n k : ℕ) (p q : Space) :=
  ∑ i ∈ range k, hop L (((i+1:ℕ):ℝ)*t) p q * mass v L t (watch W D (n+(k-i)))

lemma closed_step (hL : 0 < L) (ht : 0 < t) (v : Space → ℝ≥0∞) (W D : Weight)
    (n k : ℕ) (p q : Space) :
    closed v L t W D n (k+1) p q =
      hop L t p q * mass v L t (watch W D (n+k+1)) +
        ∫⁻ y in cell L, hop L t p y * closed v L t W D n k y q := by
  rw [closed,sum_range_succ',add_comm,Nat.zero_add,Nat.cast_one,one_mul,
    Nat.sub_zero,← Nat.add_assoc]
  congr 1
  simp only [closed,mul_sum]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc]
  rw [lintegral_mul_const _ (by fun_prop),lintegral_hop_mul_hop hL ht (by positivity)]
  refine congrArg₂ (· * ·) ?_ (congrArg (fun j => mass v L t (watch W D (n+j)))
    (Nat.add_sub_add_right k 1 i))
  congr 1;push_cast;ring

lemma iterate (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hd : Visit D F) (hF : Measurable F) (hu : 1 ≤ U) (hU : U ≠ ∞)
    (n k : ℕ) (p q : Space) :
    openEnd v L t (watch W D (n+k)) p q ≤
      U^k * (closed v L t W D n k p q + sweep v L t W D F 0 n k p q) := by
  induction k generalizing p with
  | zero => simp [closed,Pond.sweep,flow,turns,drive]
  | succ k ih =>
    rw [← Nat.add_assoc]
    refine (keep_step hv hL ht hw hd _ _ _).trans ?_
    have hm : Measurable (fun y => hop L t p y * closed v L t W D n k y q) := by
      unfold closed
      fun_prop
    rw [closed_step hL ht,sweep_step hv hL ht hw hd hF,mul_zero,zero_add,
      add_assoc (hop _ _ _ _ * _),← lintegral_add_left hm,mul_add (U^_),← lintegral_const_mul' _ _
        (by finiteness : U^(k+1) ≠ ∞)]
    refine add_le_add ((one_mul _).symm.trans_le (mul_le_mul_left (one_le_pow₀ hu) _))
      (lintegral_mono fun y => ?_)
    have he : lost v L t W F (n+k) q y ≤ U^k * lost v L t W F (n+k) q y :=
      (one_mul _).symm.trans_le (mul_le_mul_left (one_le_pow₀ hu) _)
    refine (mul_le_mul_right (mul_le_mul_right (add_le_add (ih y) he) _) _).trans_eq ?_
    ring


def EmptyTest (witness : Space → Weight) : Prop :=
  ∀ (q : Space) (P : Vec Space 0), witness q 0 P = 0

lemma bound_by_sum (h : Screen L a f g near witness B H) (he : EmptyTest witness)
    (q : Space) (P : Vec Space n) : witness q n P ≤ ∑ i, near q (P i) := by
  induction n with
  | zero => simp [he q P]
  | succ n ih =>
    rw [Fin.sum_univ_succ,add_comm (near _ _)]
    have hh := (h.hit q).step (drop P) (P 0)
    rw [show put (P 0) (drop P) = P by ext i; cases i using Fin.cases <;> simp [drop]] at hh
    exact hh.trans (add_le_add (ih (drop P)) le_rfl)

lemma joint_mass (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (n : ℕ) :
    Measurable (fun q => f q * mass v L t (watch W (witness q) n)) := by
  refine h.inner.mul ?_
  unfold mass mean
  refine Measurable.const_mul ?_ _
  apply Measurable.lintegral_prod_right
  exact (((hw.meas n).comp measurable_snd).mul (h.joint n)).mul
    ((phys_meas hv hL ht measurable_id measurable_id).comp measurable_snd)

lemma mass_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (he : EmptyTest witness) (hw : Regular W U)
    (hK : mean L (fun P => probe g P * pay v L t (W n) P) ≤ K) :
    (∫⁻ q in cell L, f q * mass v L t (watch W (witness q) n)) ≤ B*K := by
  have hm : Measurable (fun z : Space × Vec Space n =>
      f z.1 * witness z.1 n z.2 * pay v L t (W n) z.2) :=
    ((h.inner.comp measurable_fst).mul (h.joint n)).mul
      ((pay_meas hv hL ht (hw.meas n)).comp measurable_snd)
  refine le_trans (b:=∫⁻ q in cell L, mean L fun P => f q * witness q n P * pay v L t (W n) P)
    (le_of_eq (lintegral_congr fun q => ?_)) ?_
  · have hq : Measurable (fun P => watch W (witness q) n P * symHeat v L t P P) :=
      pay_meas hv hL ht ((hw.meas n).mul ((h.hit q).meas n))
    rw [mass,← mean_const L _ hq]
    exact congrArg _ (funext fun P => by unfold watch Pond.pay;ring)
  refine le_trans ?_ (mul_le_mul_right hK _)
  unfold mean
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)),
    lintegral_lintegral_swap hm.aemeasurable,mul_left_comm B,
    ← lintegral_const_mul B (show Measurable (fun P => probe g P * pay v L t (W n) P) from
      ((show Measurable (fun P : Vec Space n => probe g P) by
      have := h.outer; unfold probe;fun_prop).mul (pay_meas hv hL ht (hw.meas n))))]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  have hq : Measurable (fun q => f q * witness q n P) :=
    h.inner.mul ((h.joint n).comp (measurable_id.prodMk measurable_const))
  rw [lintegral_mul_const _ hq,← mul_assoc]
  apply mul_le_mul_left
  refine le_trans (lintegral_mono (fun q => mul_le_mul_right (bound_by_sum h he q P) (f q))) ?_
  simp only [mul_sum,probe]
  have hj (i : Fin n) : Measurable (fun q => f q * near q (P i)) :=
    (pair_meas h).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_finsetSum _ (fun i _ => hj i)]
  exact sum_le_sum fun i _ => h.left _

lemma closed_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (he : EmptyTest witness) (hw : Regular W U)
    (hK : ∀ j ≤ n+k, mean L (fun P => probe g P * pay v L t (W j) P) ≤ K) :
    (∫⁻ q in cell L, f q * closed v L t W (witness q) n k q q) ≤ turns L t k 0 0 * (B*K) := by
  simp only [closed,turns,hop_self,mul_sum,sum_mul,mul_left_comm (f _)]
  have hh := joint_mass hv hL ht h hw
  rw [lintegral_finsetSum _ (fun i _ => (hh _).const_mul _)]
  refine sum_le_sum fun i _ => ?_
  rw [lintegral_const_mul _ (hh _)]
  exact mul_le_mul_right (mass_bound hv hL ht h he hw (hK _ (by omega))) _

end Bulk.Returns
