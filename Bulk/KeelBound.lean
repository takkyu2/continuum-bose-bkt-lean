module

public import Bulk.KeelCount

/-! # Two projected endpoint moments dominate the physical marked tail -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {hn : n = r*(k+1)+m} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}

lemma reduce (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {α : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hn : n = r*(k+1)+m) (F : Space → Space → Prop)
    (P : Vec Space n) :
    (r ! : ℝ≥0∞) * ∑ ρ, tail α k r F ρ P * (Half.heat hv hL (one_div_pos.mpr hT) n).1 P (P ∘ ρ) ≤
      (ENNReal.ofReal α)^r * ∑ e : Deck.Map (Fin n) k r, charge L (1/T) F e hn (diag v L (1/T)) P := by
  refine le_trans (sum_bits ha ha' k r F P (fun ρ => (Half.heat hv hL (one_div_pos.mpr hT) n).1
    P (P ∘ ρ))) (mul_le_mul_right (sum_le_sum (fun e _ => ?_)) _)
  exact pair hv hL (one_div_pos.mpr hT) e hn P F

lemma bound (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {α : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hn : n = r*(j+1+1)+m) (hF : Detect F) :
    (r ! : ℝ≥0∞) * Tide.trace hv hL hT (tail (n:=n) α (j+1) r F) ≤
      (ENNReal.ofReal α)^r * ((m ! : ℝ≥0∞)⁻¹ *
        both L ((j+1:ℕ)*(1/T)) F r m (diag v L (1/T))) := by
  have ht := one_div_pos.mpr hT
  have he := all_charges hL ht hF (diag_meas hv hL ht (r+m)) hn
  rw [← he,Tide.trace,Lagoon.mean,mul_left_comm (r ! : ℝ≥0∞),mul_left_comm ((ENNReal.ofReal α)^r),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  exact mul_le_mul_right (lintegral_mono fun P => reduce hv hL hT ha ha' hn F P) _

lemma empty (h : n < r*(k+1)) (α : ℝ) (F : Space → Space → Prop)
    (ρ : Perm (Fin n)) (P : Vec Space n) : tail α k r F ρ P = 0 := by
  have hh (U : Finset (Fin n)) : ¬r ≤ (counted ρ k (fun i l => F (P i) (P l)) U).card := by
    intro hr
    obtain ⟨g,_⟩ := permutations hr
    have hh := Fintype.card_le_of_injective _ (g 1).injective
    simp only [Fintype.card_prod,Fintype.card_fin] at hh
    exact not_le.mpr h hh
  simp only [tail,Wire.impossible _ hh,ENNReal.ofReal_zero]

end Bulk.Keel
