module

public import Bulk.HarborMap

/-! # Factorization of all kinetic links and retention of the exterior interactions -/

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

def product (L h : ℝ) (W : Paths n j) (Q : Vec Space n) :=
  ∏ i, LoopBounds.arc L h h (Q i) (W i)

def gas (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (W : Paths n j) (Q : Vec Space n) :=
  product L h W Q * fac (-pairSum (legEnergy v L h l) W)

def full (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (ρ : Perm (Fin n)) (Y : Paths n j) :=
  Shore.dens (blockKernel (hop L h)) (legEnergy v L h l) ρ Y

lemma kinetic (L h : ℝ) (e : Deck.Map (Fin n) (k+1) r) (hn : n = r*(k+1+1)+p)
    (σ : Perm (Back r p)) (Y : Paths n j) :
    links (blockKernel (hop L h)) (Deck.join e hn σ) Y =
      (∏ i, chain (hop L h) (dest (rest e hn Y) i) (part e Y i)) *
      product L h (rest e hn Y) (ends (initial (part e Y)) (head (rest e hn Y)) ∘
        finSumFinEquiv.permCongr σ) := by
  rw [links,← Equiv.prod_comp (line e hn),Fintype.prod_sum_type,Fintype.prod_prod_type]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
  · unfold chain blockKernel
    refine prod_congr rfl fun u _ => ?_
    change blockKernel (hop L h) (part e Y i u) (Y (Deck.join e hn σ (e (i,u.castSucc)))) =
      blockKernel (hop L h) (part e Y i u)
        (blockNext (part e Y i) (fun _ _ => dest (rest e hn Y) i) u)
    rw [blockKernel_eq_arc,blockKernel_eq_arc,follow (Y:=Y) (e:=e) (hn:=hn) σ i u]
  rw [blockKernel_eq_arc,shifted (Y:=Y) (e:=e) (hn:=hn) σ i];rfl

lemma separate (E : Leg j → Leg j → ℝ) (hs : ∀ a b, E a b = E b a)
    (e : Deck.Map (Fin n) (k+1) r) (hn : n = r*(k+1+1)+p) (Y : Paths n j) :
    pairSum E Y = pairSum E (rest e hn Y) + pairSum E (fun u : Front (k+1) r => part e Y u.1 u.2)
      + ∑ u : Front (k+1) r, ∑ i, E (part e Y u.1 u.2) (rest e hn Y i) := by
  have he : Y ∘ line e hn = Sum.elim (fun u : Front (k+1) r => part e Y u.1 u.2) (rest e hn Y) :=
    funext fun a => by cases a <;> rfl
  rw [← pairSum_comp (E:=E) (line e hn) Y,he,pairSum_sum_elim hs]

lemma exterior (v : Space → ℝ≥0∞) (L : ℝ) (hh : 0 < h) (l : ℕ)
    (e : Deck.Map (Fin n) (k+1) r) (hn : n = r*(k+1+1)+p) (Y : Paths n j) :
    pairSum (legEnergy v L h l) (rest e hn Y) ≤ pairSum (legEnergy v L h l) Y := by
  rw [separate _ (legEnergy_comm v L h l) e hn Y]
  exact (le_add_of_nonneg_right (pairSum_nonneg (legEnergy_nonneg _ _ hh.le _) _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => legEnergy_nonneg _ _ hh.le _ _ _))

end Bulk.Harbor
