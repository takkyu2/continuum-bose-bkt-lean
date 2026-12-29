module

public import Bulk.ChannelLoopPair
public import Bulk.BrookBill

/-! # Counting the two adjacent positions including across the closing link -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.ChannelLoop
open MeasureTheory Finset
open scoped ENNReal Nat
open Chessboard RareArms
open BoseGas2D.Gas (links)
open BoseGas2D.Gas.LoopBounds
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {ν : Measure Space} [SigmaFinite ν] {m n i k r l : ℕ}
    {A : Ker μ} {F : S → S → ℝ≥0∞} {U V : ℝ≥0∞}

namespace Source

variable (D : Source μ ν) {E C : ℝ≥0∞}


variable {a b : Fin (n+1)} {u v : ℝ} {cost : S → S → ℝ}

def price (u v : ℝ) (a b : Fin (n+1)) :=
  v + (if b-a = 1 then u else 0) + (if a-b = 1 then u else 0)

lemma price_sum (u v : ℝ) (a : Fin (n+1)) :
    ∑ b, price u v a b = (n+1:ℕ)*v + 2*u := by
  have h₁ : ∑ b : Fin (n+1), (if b-a = 1 then u else 0) = u := by
    erw [Equiv.sum_comp (Equiv.subRight a) (fun b => if b = 1 then u else 0)]
    simp
  have h₂ : ∑ b : Fin (n+1), (if a-b = 1 then u else 0) = u := by
    erw [Equiv.sum_comp (Equiv.subLeft a) (fun b => if b = 1 then u else 0)]
    simp
  unfold price
  rw [sum_add_distrib,sum_add_distrib,h₁,h₂,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma separated (hn : 1 ≤ n) (he : a ≠ b) (ha : b-a ≠ 1) (hb : a-b ≠ 1) :
    2 ≤ (b-a).val ∧ (b-a).val < n := by
  have h₁ : (1:Fin (n+1)).val = 1 := by simp;omega
  have h₀ : (b-a).val ≠ 0 := fun h => he ((sub_eq_zero.mp (Fin.ext h : b-a = 0)).symm)
  have h₁' : (b-a).val ≠ 1 := fun h => ha (Fin.ext (h.trans h₁.symm))
  refine ⟨by omega,lt_of_not_ge (fun h => hb ?_)⟩
  have ht : (b-a)+1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add,h₁,show (b-a).val = n by omega,Nat.mod_self];rfl
  exact (neg_sub b a).symm.trans (neg_eq_of_add_eq_zero_right ht)

def charge (D : Source μ ν) (F : S → S → ℝ≥0∞) :=
  ∫⁻ X, ∫⁻ Y, D.wt X (D.start Y) * D.weightSum Y * F X Y ∂μ ∂μ

def remote (D : Source μ ν) (F : S → S → ℝ≥0∞) :=
  ∫⁻ X, ∫⁻ Y, D.weightSum X * D.weightSum Y * F X Y ∂μ ∂μ

lemma per_pair (h : Mooring.Control D.mat C E) (hr : 6 ≤ r) (hn : n+1 = 2*r)
    (hf : Measurable (Function.uncurry F)) (hs : ∀ X Y, F X Y = F Y X)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : D.charge F * (E*C^11) ≤ ENNReal.ofReal u)
    (hd : D.remote F * (E^2*C^11) ≤ ENNReal.ofReal v)
    (he : a ≠ b) :
    D.pair a b F ≤ Brook.zed D.mat r * ENNReal.ofReal (price u v a b) := by
  have hx {a b : Fin (n+1)} (ha : b-a = 1) :
      D.pair a b F ≤ Brook.zed D.mat r * ENNReal.ofReal u := by
    rw [mul_comm]
    refine (D.next h hr hn ha hf).trans ?_
    rw [← mul_assoc];exact mul_le_mul_left hc _
  by_cases ha : b-a = 1
  · refine (hx ha).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    unfold price;rw [ite_eq_left ha];split <;>linarith
  by_cases hb : a-b = 1
  · have he' : D.pair a b F = D.pair b a F := lintegral_congr fun _ =>
      congrArg (_ * ·) (hs _ _)
    rw [he']
    refine (hx hb).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    simp [price,hb,ha,hv]
  obtain ⟨h₁,h₂⟩ := separated (by omega) he ha hb
  simp only [price,ha,hb,↓reduceIte,add_zero]
  refine (D.gap h hr hn h₁ h₂ hf).trans ?_
  rw [mul_comm (Brook.zed ..),← mul_assoc]
  exact mul_le_mul_left hd _

end Source

end Bulk.ChannelLoop
