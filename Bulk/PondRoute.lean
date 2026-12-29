module

public import Bulk.PondSweep
public import Bulk.PondScreen

/-! # Integrated contribution of all contacts along the removed chain -/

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
variable {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}

lemma cost_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (n : ℕ) (s : ℝ) :
    Measurable (fun q => ∫⁻ y in cell L, hop L s q y * lost v L t W (near q) n q y) := by
  apply Measurable.lintegral_prod_right
  refine Measurable.mul (by fun_prop) (Measurable.mul h.pair ?_)
  exact open_meas hv hL ht (Z:=fun _ : Space × Space => W n)
    ((hw.meas n).comp measurable_snd) measurable_snd measurable_fst

lemma cost (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (hs : 0 < s)
    (hK : (∫⁻ p in cell L, g p * openEnd v L t (W n) p p) ≤ K) :
    (∫⁻ q in cell L, f q * ∫⁻ y in cell L, hop L s q y * lost v L t W (near q) n q y) ≤
      hop L s 0 0 * (2 * (B*K)) := by
  have hh := debit h (diagonal_meas hv hL ht (hw.meas n)) hK
  rw [hop_self]
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [← lintegral_const_mul' _ _ (pheat_ne_top hL hs _)]
  refine lintegral_mono fun q => ?_
  have hl : Measurable (near q) := h.pair.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun y => hop L s q y * lost v L t W (near q) n q y) :=
    Measurable.mul (by fun_prop) (lost_meas hv hL ht hw hl _ _)
  rw [← lintegral_const_mul _ hm,← lintegral_const_mul' _ _ (pheat_ne_top hL hs _)]
  refine lintegral_mono fun y => ?_
  have hg := open_trade hv hL ht (hw.meas n) (α:=1) (β:=1) (by simp) y q
  simp only [one_mul] at hg
  refine le_trans (mul_le_mul_right (mul_le_mul' (hop_le hL hs q y)
    (mul_le_mul_right hg (near q y))) (f q)) ?_
  exact le_of_eq (by ring)

lemma flow_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U) (n k : ℕ) :
    Measurable (fun q => f q * flow v L t W (near q) n k q q) := by
  refine h.inner.mul (Finset.measurable_sum _ fun i _ => ?_)
  exact cost_meas hv hL ht h hw _ _

lemma total_flow (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L a f g near witness B H) (hw : Regular W U)
    (hK : ∀ j ≤ n+k, (∫⁻ p in cell L, g p * openEnd v L t (W j) p p) ≤ K) :
    (∫⁻ q in cell L, f q * flow v L t W (near q) n k q q) ≤
      turns L t k 0 0 * (2 * (B*K)) := by
  simp only [flow,drive,mul_sum,turns,sum_mul]
  have hm (i : ℕ) : Measurable (fun q => f q * ∫⁻ y in cell L,
      hop L (((i+1:ℕ):ℝ)*t) q y * lost v L t W (near q) (n+(k-(i+1))) q y) :=
    h.inner.mul (cost_meas hv hL ht h hw _ _)
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  exact sum_le_sum fun i _ => cost hv hL ht h hw (by positivity) (hK _ (by omega))

end Bulk.Pond
