module

public import Bulk.PondStep

/-! # Reducing an equivariant sum of position scores to label zero -/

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

def pay (v : Space → ℝ≥0∞) (L t : ℝ) (G : Law n) (P : Vec Space n) :=
  G P * symHeat v L t P P

lemma pay_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hG : Measurable G) :
    Measurable (pay v L t G) := hG.mul (phys_meas hv hL ht measurable_id measurable_id)

lemma pay_sym (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hs : Symm G) :
    Symm (pay v L t G) := by
  intro P σ
  cases n with
  | zero => rw [show P ∘ σ = P by ext i;exact Fin.elim0 i]
  | succ n =>
    have he := wheel_rel hv hL ht 0 (fun _ => 1) 0 (0:Fin (n+1)) P P σ
    simp only [wheel_zero,one_mul] at he
    rw [pay,pay,hs P σ,he]

lemma relabel_all {G : Law (n+1)} (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hG : Measurable G) (hs : Symm G) {J : Fin (n+1) → Law (n+1)}
    (hm : ∀ i, Measurable (J i)) (he : ∀ i P, J i (P ∘ swap 0 i) = J 0 P) :
    mean L (fun P => (∑ i, J i P) * pay v L t G P) =
      ∫⁻ p in cell L, mean L (fun X : Vec Space n => J 0 (put p X) * pay v L t G (put p X)) := by
  have hJ (i) : Measurable (fun P => J i P * pay v L t G P) :=
    (hm i).mul (pay_meas hv hL ht hG)
  have hi (i) : (∫⁻ P, J i P * pay v L t G P ∂Measure.pi fun _ => box L) =
      ∫⁻ p in cell L, ∫⁻ X : Vec Space n, J 0 (put p X) * pay v L t G (put p X)
        ∂Measure.pi fun _ => box L := by
    rw [← BoseGas2D.Gas.lintegral_comp_relabel (swap 0 i)]
    simp_rw [he i, pay_sym hv hL ht hs _ (swap 0 i)]
    exact Unfold.lintegral_pi_cons _ (hJ 0)
  simp only [mean,sum_mul]
  rw [lintegral_finsetSum _ (fun i _ => hJ i)]
  simp_rw [hi]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Reef.factorial,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero))]

lemma density_le (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (hw : Regular W U) (hF : Measurable F) (n : ℕ) :
    (∫⁻ p in cell L, F p * openEnd v L t (W n) p p) ≤
      mean L (fun P => probe F P * pay v L t (W (n+1)) P) := by
  unfold probe
  rw [relabel_all hv hL ht (hw.meas _) (hw.sym _) (J:=fun i P => F (P i))
    (fun _ => by fun_prop) (fun i P => by simp)]
  refine lintegral_mono fun p => ?_
  have hm : Measurable (fun X : Vec Space n => W n X * symHeat v L t (put p X) (put p X)) :=
    (hw.meas n).mul (phys_meas hv hL ht (X:=fun X => put p X) (Y:=fun X => put p X)
      (by fun_prop) (by fun_prop))
  rw [openEnd,← mean_const L _ hm]
  refine mul_le_mul_right (lintegral_mono fun X => ?_) _
  rw [put_zero,pay]
  exact mul_le_mul_right (mul_le_mul_left (hw.lo X p) _) _

end Bulk.Pond
