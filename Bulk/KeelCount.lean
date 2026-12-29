module

public import Bulk.KeelSum

/-! # Counting ordered assignments with exactly m unused names -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Keel
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck
open scoped ENNReal Nat
variable {ι : Type} [Fintype ι] {n m j k r a : ℕ}
    {v : Space → ℝ≥0∞} {L T t s d : ℝ} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t}
    {e : Deck.Map (Fin n) k r} {P Q : Vec Space n}
open BoseGas2D.Gas (lintegral_comp_relabel lintegral_sum_type)
variable {M : Space → Space → ℝ≥0∞} {g : Space → ℝ≥0∞} {F : Space → Space → Prop}
    {J : Vec Space (r+m) → ℝ≥0∞}

lemma count (ι : Type) [Fintype ι] (h : n = Fintype.card ι + m) :
    (m ! : ℝ≥0∞) * (Fintype.card (ι ↪ Fin n) : ℝ≥0∞) = n ! := by
  have he := Nat.factorial_mul_descFactorial (show Fintype.card ι ≤ n by omega)
  rw [show n - Fintype.card ι = m by omega] at he
  rw [Fintype.card_embedding_eq,Fintype.card_fin,← Nat.cast_mul,he]

lemma discount (ι : Type) [Fintype ι] (h : n = Fintype.card ι + m) :
    (n ! : ℝ≥0∞)⁻¹ * (Fintype.card (ι ↪ Fin n) : ℝ≥0∞) = (m ! : ℝ≥0∞)⁻¹ := by
  have h₁ : (m ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h₂ : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply le_antisymm <;> rw [← ENNReal.mul_le_mul_iff_right h₁ (ENNReal.natCast_ne_top _)]
  all_goals rw [mul_left_comm,count ι h,ENNReal.inv_mul_cancel h₂ (ENNReal.natCast_ne_top _),
    ENNReal.mul_inv_cancel h₁ (ENNReal.natCast_ne_top _)]

lemma all_charges (hL : 0 < L) (ht : 0 < t) (hF : Detect F) (hJ : Measurable J)
    (hn : n = r*(j+1+1)+m) :
    (n ! : ℝ≥0∞)⁻¹ * (∫⁻ P : Vec Space n, ∑ e : Deck.Map (Fin n) (j+1) r, charge L t F e hn J P
      ∂Measure.pi fun _ => box L) = (m ! : ℝ≥0∞)⁻¹ * both L ((j+1:ℕ)*t) F r m J := by
  rw [lintegral_finsetSum _ (fun e _ => charge_meas L t hF hJ e hn)]
  simp_rw [charge_int hL ht hF hJ]
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact congrArg (· * _) (discount (n:=n) (m:=m) (Fin r × Fin (j+1+1)) (by simpa using hn))

end Bulk.Keel
