module

public import Bulk.CanalRoot

/-! # The initial and terminal points retained by the grid decomposition -/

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

def line (e : Deck.Map (Fin n) (k+1) r) (hn : n = r*(k+1+1)+p) :
    Front (k+1) r ⊕ Fin (r+p) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans (source e hn)

def part (e : Deck.Map (Fin n) (k+1) r) (Y : Paths n j) : Canal.Matrix r (k+1) j :=
  fun i u => Y (e (i,u.castSucc))

def rest (e : Deck.Map (Fin n) (k+1) r) (hn : n = r*(k+1+1)+p) (Y : Paths n j) :
    Paths (r+p) j := fun u => Y (line e hn (.inr u))

def initial (X : Canal.Matrix r (k+1) j) : Vec Space r := fun i => X i 0 0

def dest (W : Paths (r+p) j) : Vec Space r := fun i => W (Keel.left r p i) 0

def ends (P : Vec Space r) (Q : Vec Space (r+p)) : Vec Space (r+p) :=
  Sum.elim P (fun i => Q (finSumFinEquiv (.inr i))) ∘ finSumFinEquiv.symm

def head (W : Paths n j) : Vec Space n := fun i => W i 0

lemma last_read (i : Fin r) : rest e hn Y (Keel.left r p i) = Y (last e i) := by
  simp [rest,Keel.left,line,source,last];rfl

lemma ends_read (u : Back r p) :
    ends (initial (part e Y)) (head (rest e hn Y)) (finSumFinEquiv u) =
      Y (sink e hn (.inr u)) 0 := by
  cases u <;> simp [ends,head,rest,line,source,sink,initial,part]

lemma shifted (σ : Perm (Back r p)) (i : Fin (r+p)) :
    Y (Deck.join e hn σ (line e hn (.inr i))) 0 =
      (ends (initial (part e Y)) (head (rest e hn Y)) ∘ finSumFinEquiv.permCongr σ) i := by
  simp only [Function.comp_apply,Equiv.permCongr_apply,ends_read]
  exact congrArg (fun a => Y a 0) (join_right σ _)

lemma follow (σ : Perm (Back r p)) (i : Fin r) (u : Fin (k+1)) :
    Y (Deck.join e hn σ (e (i,u.castSucc))) 0 =
      blockNext (part e Y i) (fun _ _ => dest (rest e hn Y) i) u 0 := by
  have he : Deck.join e hn σ (e (i,u.castSucc)) = e (i,u.succ) := join_left σ (i,u)
  rw [he]
  simp only [dest,last_read]
  unfold blockNext
  by_cases hu : u.val+1 < k+1
  · rw [dif_pos hu]
    rfl
  rw [dif_neg hu]
  have he' : u.succ = Fin.last (k+1) := Fin.ext (by simp;omega)
  rw [he'];rfl

end Bulk.Harbor
