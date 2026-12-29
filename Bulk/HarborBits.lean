module

public import Bulk.CanalRoot

/-! # Counting long paths by ordered lists of disjoint labels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Harbor
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Shoal Estuary Classical
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_blocks)
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s h d b x R A H c δ θ C ε α η : ℝ}
    {n m j k r l a p : ℕ} {O : Fin m → Space} {y z o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Canal Deck Bay Wire Sail Basin
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim pairSum_nonneg lintegral_comp_relabel)
variable {Y : Paths n j} {ρ : Perm (Fin n)} {e : Deck.Map (Fin n) (k+1) r}
    {hn : n = r*(k+1+1)+p} {σ : Perm (Back r p)} {X : Canal.Matrix r (k+1) j}
    {Z : Back r p → Leg j} {P : Vec Space r} {W : Paths (r+p) j}

def bad (L R s : ℝ) (O : Fin m → Space) (k : ℕ) (ρ : Perm (Fin n)) (Y : Paths n j)
    (i l : Fin n) := Fail L R s O (fun u : Fin (k+1) => Y (path ρ i u.val)) (Y l 0)

def fee (L R s α : ℝ) (O : Fin m → Space) (k r : ℕ) (ρ : Perm (Fin n)) (Y : Paths n j) :=
  ENNReal.ofReal (chance (markWeight α) (fun U =>
    r ≤ (counted ρ (k+1) (bad L R s O k ρ Y) U).card))

def assigned (L R s : ℝ) (O : Fin m → Space) (e : Deck.Map (Fin n) (k+1) r) (Y : Paths n j) :=
  ∏ i, Deck.flag (Fail L R s O (fun u : Fin (k+1) => Y (e (i,u.castSucc))) (Y (last e i) 0))

lemma flags (L R s : ℝ) (O : Fin m → Space) (e : Deck.Map (Fin n) (k+1) r)
    (ρ : Perm (Fin n)) (Y : Paths n j) :
    Deck.flag (Valid ρ (bad L R s O k ρ Y) e) =
      assigned L R s O e Y * Deck.flag (Follows e ρ) := by
  by_cases he : Follows e ρ
  · have hh (i) : (fun u : Fin (k+1) => Y (e (i,u.castSucc))) =
        (fun u : Fin (k+1) => Y (path ρ (Deck.first e i) u.val)) :=
      funext fun u => congrArg Y (follows_path he i u.castSucc)
    simp only [assigned,hh,Valid,he,true_and,Deck.flag,↓reduceIte,mul_one]
    by_cases hf : ∀ i, bad L R s O k ρ Y (Deck.first e i) (last e i)
    · unfold bad at hf ⊢
      simp [hf]
    rw [if_neg hf]
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  simp [Valid,Deck.flag,he]

lemma bits (ha : 0 ≤ α) (ha' : α ≤ 1) (k r : ℕ)
    (L R s : ℝ) (O : Fin m → Space) (Y : Paths n j) (g : Perm (Fin n) → ℝ≥0∞) :
    (r ! : ℝ≥0∞) * ∑ ρ, fee L R s α O k r ρ Y * g ρ ≤
      (ENNReal.ofReal α)^r * ∑ e : Deck.Map (Fin n) (k+1) r, assigned L R s O e Y *
        ∑ ρ, Deck.flag (Follows e ρ) * g ρ := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc (r ! : ℝ≥0∞)]
  refine le_trans (sum_le_sum (fun ρ _ => mul_le_mul_left
    (Deck.cost ha ha' ρ (k+1) r (bad L R s O k ρ Y)) (g ρ))) ?_
  simp only [flags,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [sum_comm]

end Bulk.Harbor
