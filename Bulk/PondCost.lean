module

public import Bulk.PondStay
public import Bulk.PondRoute

/-! # A close-pair bound at finite particle number -/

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

def bill (L t : ℝ) (k : ℕ) (U V R B H K α β : ℝ≥0∞) :=
  U^(k+1) * ((R * (turns L t k 0 0 * V) + turns L t k 0 0 * (2 * (B*K))) + (α*H+β)*K)

lemma sweep_bound (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L (k*t) f g near witness B H) (hw : Regular W U)
    (hk : 0 < k) (he : α * β = 1) (ha' : α ≠ ∞) (hR : (∫⁻ q in cell L, f q) ≤ R)
    (hK : ∀ j ≤ n+k, (∫⁻ p in cell L, g p * openEnd v L t (W j) p p) ≤ K) :
    (∫⁻ q in cell L, f q * sweep v L t W (witness q) (near q) V n k q q) ≤
      (R * (turns L t k 0 0 * V) + turns L t k 0 0 * (2 * (B*K))) + (α*H+β)*K := by
  have hm := flow_meas hv hL ht h hw n k
  have hh : ∀ q, turns L t k q q = turns L t k 0 0 := fun _ => by simp [turns,hop_self]
  have ha : Measurable (fun q => f q * (turns L t k 0 0 * V)) := h.inner.mul_const _
  have he' : Measurable (fun q => f q * (turns L t k 0 0 * V) +
      f q * flow v L t W (near q) n k q q) := ha.add hm
  simp only [sweep,hh,mul_add (f _)]
  rw [lintegral_add_left he',lintegral_add_left ha,lintegral_mul_const _ h.inner]
  refine add_le_add (add_le_add (mul_le_mul_left hR _) (total_flow hv hL ht h hw hK)) ?_
  have hh' := stay hv hL ht (show 0 < (k:ℝ)*t by positivity) h hw he ha' (hK n (by omega))
  cases k with
  | zero => omega
  | succ k => exact hh'

lemma spend (hv : IsRepulsive v) (hL : 0 < L) (ht : 0 < t)
    (h : Screen L (k*t) f g near witness B H) (hw : Regular W U)
    (hu : 1 ≤ U) (hU : U ≠ ∞) (hk : 0 < k) (he : α * β = 1) (ha' : α ≠ ∞)
    (hR : (∫⁻ q in cell L, f q) ≤ R)
    (hK : ∀ j ≤ n+k, (∫⁻ p in cell L, g p * openEnd v L t (W j) p p) ≤ K)
    (hV : ∀ j ≤ n+k, mass v L t (W j) ≤ V) :
    (∫⁻ q in cell L, U * (f q * openEnd v L t (watch W (witness q) (n+k)) q q)) ≤
      bill L t k U V R B H K α β := by
  unfold bill
  refine le_trans ?_ (mul_le_mul_right (sweep_bound (V:=V) hv hL ht h hw hk he ha' hR hK) _)
  rw [← lintegral_const_mul' _ _ (by finiteness : U^(k+1) ≠ ∞)]
  refine lintegral_mono fun q => ?_
  have hl : Measurable (near q) := h.pair.comp (measurable_const.prodMk measurable_id)
  have hh := iterate hv hL ht hw (h.hit q) hl hu hU n k q q (fun j _ hj => hV _ hj)
  exact (mul_le_mul_right (mul_le_mul_right hh _) _).trans_eq (by ring)

end Bulk.Pond
