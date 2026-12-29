module

public import Bulk.PondLabel

/-! # Two bounds on the location of a close neighbour -/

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

structure Screen (L r : ℝ) (f g : Space → ℝ≥0∞) (near : Space → Space → ℝ≥0∞)
    (witness : Space → Weight) (B H : ℝ≥0∞) : Prop where
  inner : Measurable f
  outer : Measurable g
  pair : Measurable fun z : Space × Space => near z.1 z.2
  joint : ∀ n, Measurable fun z : Space × Vec Space n => witness z.1 n z.2
  hit : ∀ q, Visit (witness q) (near q)
  cover : ∀ q, f q ≤ g q
  left : ∀ p, (∫⁻ q in cell L, f q * near q p) ≤ B*g p
  right : ∀ q, (∫⁻ p in cell L, f q * near q p) ≤ B*g q
  late : ∀ {n} (P : Vec Space n) y, (∫⁻ q in cell L, f q * hop L r q y * witness q n P) ≤ H*g y

lemma diagonal_meas (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (hG : Measurable G) :
    Measurable (fun p => openEnd v L t G p p) :=
  open_meas hv hL ht (Z:=fun _ : Space => G)
    (hG.comp measurable_snd) measurable_id measurable_id

lemma pair_meas (h : Screen L a f g near witness B H) :
    Measurable (fun z : Space × Space => f z.1 * near z.1 z.2) :=
  (h.inner.comp measurable_fst).mul h.pair

lemma debit (h : Screen L a f g near witness B H) (hF : Measurable F)
    (hK : (∫⁻ p in cell L, g p * F p) ≤ K) :
    (∫⁻ q in cell L, ∫⁻ y in cell L, (f q * near q y) * (F y + F q)) ≤ 2 * (B*K) := by
  have hm := pair_meas h
  have h₁ : Measurable (fun z : Space × Space => f z.1 * near z.1 z.2 * F z.2) :=
    hm.mul (hF.comp measurable_snd)
  have h₂ : Measurable (fun q => ∫⁻ y in cell L, f q * near q y * F y) :=
    h₁.lintegral_prod_right
  simp only [mul_add]
  have hj (q : Space) : Measurable (fun y => f q * near q y * F y) :=
    h₁.comp (measurable_const.prodMk measurable_id)
  simp_rw [lintegral_add_left (hj _)]
  rw [lintegral_add_left h₂,lintegral_lintegral_swap h₁.aemeasurable,two_mul]
  have h₃ : Measurable (fun p => g p * F p) := h.outer.mul hF
  refine le_trans ?_ (add_le_add (mul_le_mul_right hK B) (mul_le_mul_right hK B))
  rw [← lintegral_const_mul B h₃]
  apply add_le_add
  · refine lintegral_mono fun p => ?_
    have hh : Measurable (fun q => f q * near q p) := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hh,← mul_assoc]
    exact mul_le_mul_left (h.left p) _
  refine lintegral_mono fun q => ?_
  have hh : Measurable (fun p => f q * near q p) := hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hh,← mul_assoc]
  exact mul_le_mul_left (h.right q) _

end Bulk.Pond
