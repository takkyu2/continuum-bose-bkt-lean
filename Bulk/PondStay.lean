module

public import Bulk.PondLate

/-! # Balancing the two diagonal contributions for a distant label -/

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

lemma stay (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t) (ha : 0 < a)
    (h : Screen L a f g near witness B H) (hw : Regular W U)
    (he : α * β = 1) (ha' : α ≠ ∞)
    (hK : (∫⁻ p in cell L, g p * openEnd v L t (W n) p p) ≤ K) :
    (∫⁻ q in cell L, f q * ∫⁻ y in cell L, hop L a q y * openEnd v L t (watch W (witness q) n) y q)
       ≤ (α*H+β)*K := by
  let J := fun q y => f q * hop L a q y * openEnd v L t (watch W (witness q) n) y y
  let X := fun q => g q * openEnd v L t (W n) q q
  have hm : Measurable X := h.outer.mul (diagonal_meas hv hL ht (hw.meas n))
  rw [add_mul,mul_assoc]
  refine le_trans ?_ (add_le_add (mul_le_mul_right (late_total hv hL ht h hw n hK) α)
    (mul_le_mul_right hK β))
  change _ ≤ α * (∫⁻ q in cell L, ∫⁻ y in cell L, J q y) + β * ∫⁻ q in cell L, X q
  rw [← lintegral_const_mul' _ _ ha',← lintegral_const_mul _ hm,
    ← lintegral_add_right _ (hm.const_mul β)]
  refine lintegral_mono fun q => ?_
  have hw' : Measurable (watch W (witness q) n) := (hw.meas n).mul ((h.hit q).meas n)
  have hq : Measurable (fun y => hop L a q y * openEnd v L t (watch W (witness q) n) y q) :=
    Measurable.mul (by fun_prop) (open_meas hv hL ht
      (Z:=fun _ : Space => watch W (witness q) n)
      (hw'.comp measurable_snd) measurable_id measurable_const)
  have hy : Measurable (fun y => hop L a q y) := by fun_prop
  have hxy : β * X q = ∫⁻ y in cell L, hop L a q y * (β * X q) := by
    rw [lintegral_mul_const _ hy,lintegral_hop hL ha,one_mul]
  rw [← lintegral_const_mul _ hq,← lintegral_const_mul' _ _ ha', hxy,
    ← lintegral_add_right _ (hy.mul_const _)]
  refine lintegral_mono fun y => ?_
  have hh : openEnd v L t (watch W (witness q) n) q q ≤ openEnd v L t (W n) q q :=
    open_mono _ _ _ _ _ fun P =>
      (mul_le_mul_right ((h.hit q).bound P) (W n P)).trans_eq (mul_one _)
  refine le_trans (mul_le_mul_right (mul_le_mul_right
    (open_trade hv hL ht hw' he y q) _) _) ?_
  rw [mul_add (hop _ _ _ _),mul_add (f q)]
  apply add_le_add
  · exact le_of_eq (by unfold J;ring)
  exact le_trans (mul_le_mul' (h.cover q)
    (mul_le_mul_right (mul_le_mul_right hh _) _)) (le_of_eq (by unfold X;ring))

end Bulk.Pond
