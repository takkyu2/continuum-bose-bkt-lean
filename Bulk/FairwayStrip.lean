module

public import Bulk.FairwayLay

/-! # Retaining an arbitrary weight on a deleted path -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Fairway
open MeasureTheory
open _root_.Finset hiding dens
open scoped ENNReal Nat
open Kernel Limit LoopBounds Half
open Filter Topology Littoral
open Basin (fac fac_mul fac_pos fac_le fac_zero fac_fin fac_shift)
open Estuary (Leg)
open Bay (Paths)
open BoseGas2D.Gas (links pairSum orbit measurable_links pairSum_nonneg)
open BoseGas2D.Gas.LoopBounds (blockKernel)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : Space → ℝ≥0∞} {L T β t s h d b x R A H c δ θ C ε α η K I B D M u : ℝ}
    {n m j k r l a p q i N : ℕ} {O : Fin m → Space} {y z o : Space} {U V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hh : 0 < h} {hT : 0 < T}
    {Y : Paths n j} {π : Perm (Fin n)} {g w : Leg j → ℝ} {X : ι → Leg j}


open Cove (Vec)
open Deck (Follows flag Front Back)
open Sail (path)
open Canal (chain law)
open Breakers (Z)
open BoseGas2D.Gas (pairSum_comp)
open Classical
variable {G : Model (Leg j)} {r₀ : Perm ι} {i₀ w₀ : ι} {F : Paths k j → Space → ℝ≥0∞}
    {e : Deck.Map (Fin n) (k+1) 1} {hn : n = 1*(k+1+1)+p} {σ : Perm (Back 1 p)}
    {Q : Vec Space (1+p)} {P : Vec Space 1} {D₀ : Space → Space → ℝ≥0∞}

variable {W : Paths (k+1) j → Space → ℝ≥0∞} {D : Paths (1+p) j}
open Anchor (apply₂)

def single (k : ℕ) : Fin k ≃ Front k 1 where
  toFun u := (0,u)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim ..) rfl

lemma split (he : Follows e π) (hn : n = 1*(k+1+1)+p) (G : Model (Leg j)) (Y : Paths n j) :
    pairSum G.E Y = pairSum G.E (Harbor.rest e hn Y) + due G (k+1) π (Deck.first e 0) Y := by
  rw [Harbor.separate _ G.symm e hn Y,add_assoc,due,others,take_eq he]
  refine congrArg (_+·) (congrArg₂ (·+·) ?_ ?_)
  · exact (pairSum_comp (E:=G.E) (single (k+1))
      (fun u => Harbor.part e Y u.1 u.2)).symm
  rw [← Equiv.sum_comp (single (k+1))]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Harbor.line e hn),Fintype.sum_sum_type]
  have h₀ (i : Front (k+1) 1) := (address he hn (.inl i)).mpr ⟨i,rfl⟩
  have h₁ (i : Fin (1+p)) : Harbor.line e hn (.inr i) ∉ ids (k+1) π (Deck.first e 0) := by
    rw [address he hn];simp
  simp only [h₀,h₁,↓reduceIte,sum_const_zero,zero_add]
  rfl

def carry (L h : ℝ) (W : Paths (k+1) j → Space → ℝ≥0∞) (y : Space)
    (X : Paths (k+1) j) := chain (hop L h) y X * W X y

def detached (v : Space → ℝ≥0∞) (L h : ℝ) (l : ℕ) (W : Paths (k+1) j → Space → ℝ≥0∞)
    (τ : Perm (Fin (1+p))) (X : Canal.Matrix 1 (k+1) j) (D : Paths (1+p) j) :=
  carry L h W (Harbor.dest D 0) (X 0) *
    Harbor.gas v L h l D (Harbor.target (Harbor.initial X) D τ)

lemma stripped (hv : IsRepulsive v) (hL : 0 < L) (hh : 0 < h)
    (W : Paths (k+1) j → Space → ℝ≥0∞) (e : Deck.Map (Fin n) (k+1) 1)
    (hn : n = 1*(k+1+1)+p) (σ : Perm (Back 1 p)) (Y : Paths n j) :
    let π := Deck.join e hn σ
    let G := Inshore.gas hv hL hh j
    Shore.dens G.M G.E π Y * lift G W π (Deck.first e 0) Y ≤
      detached v L h (Kernel.cutoff hv hL) W (finSumFinEquiv.permCongr σ)
        (Harbor.part e Y) (Harbor.rest e hn Y) := by
  intro π G
  have he : Follows e π := follows_join e hn σ
  rw [lift]
  split
  case isFalse => rw [mul_zero];exact zero_le
  have hp := split he hn G Y
  have hx : Y (path π (Deck.first e 0) (k+1)) 0 = Harbor.dest (Harbor.rest e hn Y) 0 := by
    rw [← Deck.last_path he,Harbor.dest,Harbor.last_read]
  rw [hx,take_eq he]
  have hfac : fac (-pairSum G.E Y) * fac (due G (k+1) π (Deck.first e 0) Y) =
      fac (-pairSum G.E (Harbor.rest e hn Y)) := by
    rw [fac_mul,hp];congr 1;ring
  change links (blockKernel (hop L h)) (Deck.join e hn σ) Y * fac (-pairSum G.E Y) * _ ≤ _
  rw [Harbor.kinetic,Fin.prod_univ_one,mul_assoc _ (fac (-pairSum G.E Y)),
    ← mul_assoc (fac (-pairSum G.E Y)),hfac]
  unfold detached carry Harbor.gas Harbor.target
  change _ ≤ _ * (_ * fac (-pairSum G.E (Harbor.rest e hn Y)))
  exact le_of_eq (by ring)

end Bulk.Fairway
