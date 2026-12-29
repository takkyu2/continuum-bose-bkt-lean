module

public import Bulk.SpurClass
public import Bulk.SpurCollect

/-! # Replacing the terminal column of the unmatched row -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Spur
open Bulk.Rail
open Wire Classical Finset Bulk.Cubic Choice
open Route (Way Paint)
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k M : ℕ} [NeZero k]
    {m : Mask k} {π σ τ : Perm ι} {c : ι → Paint} {a b : ι → Bool}
    {u v : Coins k M} {i j : ι} {r p : ℝ}
variable {D : Board ι k} {z : Space} {A : Reading D z}
    {κ : Kept m M ↪ ι} {w : ι → Way → Bool → ℝ}
variable {x y : Vertex k} {s : ℝ}


section
omit [NeZero k]

structure Plug (D : Board ι k) (D' : ι → Board ι k) (r : ℝ) (y : Vertex k) : Prop where
  bound : ∀ e, Bounded (D' e) r
  back : ∀ σ : Perm ι, ∀ i, D.start i → D.back σ = (D' (σ i)).back σ
  same : ∀ e j, j ≠ e → ∀ i, D.val i j = (D' e).val i j
  keep : ∀ e j, j ≠ e → ∀ i d b, Valid D i j d b ↔ Valid (D' e) i j d b
  hit : ∀ e i d b, D.start i → site D i d b = y → Valid (D' e) i e d b

variable {D' : ι → Board ι k}

lemma Plug.ticket_eq (hp : Plug D D' r y) {e j : ι} (hj : j ≠ e) (i : ι) (b : Bool) :
    ticket D r i j none b = ticket (D' e) r i j none b := by
  simp only [ticket,price,hp.same e j hj,hp.keep e j hj]

lemma Plug.restore (hp : Plug D D' r y) (h : Bounded D r)
    (ha : Allow D τ c a) (hs : Same c τ σ) (hb : Break D c a x y σ i) :
    mass D r τ c a = mass (D' (σ i)) r σ c a := by
  have ht : D.back τ = D.back σ := by
    apply D.same
    intro j hj
    apply hs
    cases hd : c j with
    | none => rfl
    | some _ => exact (hj (ha _ _ hd).1).elim
  rw [h.factor,(hp.bound _).factor,ht,hp.back _ _ hb.1]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  by_cases hji : j = i
  · subst j
    obtain ⟨d,hd,he⟩ := hb.2.2.1
    rw [hd,h.equal (ha i d hd),(hp.bound _).equal (hp.hit _ _ _ _ hb.1 he)]
  have hj : σ j ≠ σ i := fun he => hji (σ.injective he)
  cases hd : c j with
  | none => rw [hs j hd,hp.same _ _ hj,hp.ticket_eq hj]
  | some d =>
    rw [h.equal (ha _ _ hd),(hp.bound _).equal
      ((hp.keep _ _ hj _ _ _).mp (hb.2.2.2 j hji d hd))]

end

variable {D' : ι → Board ι k}

lemma Plug.pay (hp : Plug D D' r y) (h : Bounded D r) (x : Vertex k) :
    bill D r x y ≤ ∑ σ, ∑ i, if D.start i ∧ D.stop x (σ i) then
      total (D' (σ i)) σ else 0 := by
  let f (c : ι → Paint) (a : ι → Bool) (σ : Perm ι) (i : ι) :=
    if D.start i ∧ D.stop x (σ i) then mass (D' (σ i)) r σ c a else 0
  have he (c : ι → Paint) (a : ι → Bool) := paid_all (x:=x) (y:=y) h c a (f c a)
    (fun τ σ i ha hs hb => by dsimp only [f];rw [hp.restore h ha hs hb,ite_eq_left ⟨hb.1,hb.2.1⟩])
  refine le_trans (sum_le_sum (s:=univ) fun c _ => sum_le_sum (s:=univ) fun a _ => he c a) ?_
  simp_rw [show ∀ c, (∑ a, ∑ σ, ∑ i, f c a σ i) = ∑ σ, ∑ i, ∑ a, f c a σ i from
    fun c => by rw [sum_comm];exact sum_congr rfl fun _ _ => sum_comm]
  rw [sum_comm]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases ht : D.start i ∧ D.stop x (σ i)
  · simp only [f,ite_eq_left ht,whole (hp.bound _)]
    exact le_rfl
  simp [f,ht]

end Bulk.Spur
