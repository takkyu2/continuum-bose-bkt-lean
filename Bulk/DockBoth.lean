module

public import Bulk.DockCapacity
public import Bulk.DockGreedy

/-! # One set of short segments with separated endpoints on both sides -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dock
open MeasureTheory Finset Kernel Limit LoopBounds Cove Half Deck Keel Basin Current Lagoon Hull
open Filter Topology Inlet Cane Shoal
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s d b x y u R A H B c δ θ C ε α η : ℝ}
    {n m j k r l : ℕ} {O : Fin m → Space} {p q o : Space} {K V : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Mast Wire Sail Classical
open BoseGas2D.Gas (orbit)
variable {P : Vec Space n} {π : Perm (Fin n)} {F : Space → Space → Prop}
open Pier Tide Fen Rush Reed Pond
variable {S U : Finset (Fin n)} {i l' : Fin n} {R₀ : ℝ}

def Suitable (L R b s x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (P : Vec Space n) :=
  ∃ S : Finset (Fin n), x ≤ S.card ∧
    (∀ i ∈ S, k < (orbit π i).card ∧ (∃ j, Inside L (2*R) (O j) (P i)) ∧
      torusNorm L (P (path π i k)-P i) < s ∧ ∀ l ∈ S, i ≠ l →
        b ≤ torusNorm L (P l-P i) ∧ b ≤ torusNorm L (P (path π l k)-P (path π i k))) ∧
    ∃ U ⊆ S, S.card ≤ (2*k+1)*U.card ∧ ∀ i ∈ U, ∀ l ∈ U, ∀ r t : ℕ, r ≤ k → t ≤ k →
      path π i r = path π l t → i = l ∧ r = t

def lost (L R b s x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (P : Vec Space n) : ℝ≥0∞ :=
  if Suitable L R b s x O k π P then 0 else 1

lemma paired (h : Separated L (2*R) O) (hR : 0 < R) (hr : R₀ ≤ R) (hs : s ≤ R)
    (hb : b ≤ 2*(2*R)) (hx : 3*x ≤ y)
    (hl : Plenty L R₀ b y O k π P) (hc : shortage L (2*R) b O n P ≤ x)
    (he : ((moved k (Far L R s O) π P).card:ℝ) ≤ x) :
    Suitable L R b s x O k π P := by
  obtain ⟨S,hS,hp⟩ := hl
  obtain ⟨V,hV,hv⟩ := avoid h (by positivity) hb π P k
  let W := moved k (Far L R s O) π P
  let D := S \ (W ∪ V)
  have hd : D ⊆ S := sdiff_subset
  have hd' (i) (hi : i ∈ D) : i ∉ W ∧ i ∉ V := by simpa using (mem_sdiff.mp hi).2
  have ht (i) (hi : i ∈ D) : At L R O (P i) := by
    obtain ⟨j,hj⟩ := (hp _ (hd hi)).2.1
    exact ⟨j,inside_mono hj (by linarith)⟩
  have hu (i) (hi : i ∈ D) : torusNorm L (P (path π i k)-P i) < s :=
    lt_of_not_ge fun hf => (hd' _ hi).1 (mem_filter.mpr ⟨mem_univ _,
      (hp _ (hd hi)).1,Or.inl (ht i hi),hf⟩)
  have ha (i) (hi : i ∈ D) : At L (2*R) O (P (path π i k)) := by
    obtain ⟨j,hj⟩ := ht i hi
    have hl := Survive.torusNorm_add_le L (P (path π i k)-P i) (P i-O j)
    rw [sub_add_sub_cancel] at hl
    exact ⟨j,by unfold Inside at *;linarith [hu i hi]⟩
  obtain ⟨U,hh,hU,hg⟩ := greedy (π:=π) (S:=D) (k:=k) (fun i hi => (hp _ (hd hi)).1)
  refine ⟨D,?_,fun i hi => ⟨(hp _ (hd hi)).1,ht _ hi,hu _ hi,fun l hl hne =>
    ⟨(hp _ (hd hi)).2.2 _ (hd hl) hne,hv _ (hd' i hi).2 (ha _ hi) _ (hd' l hl).2 (ha _ hl) hne⟩⟩,
    U,hh,hU,fun i hi l hl _ _ => distinct (hg _ hi) (hg _ hl)⟩
  have hf := card_le_card (show S ⊆ D ∪ (W ∪ V) from fun i hi => by
    by_cases e : i ∈ W ∪ V
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩))
  have h₁ : S.card ≤ D.card + (W.card + V.card) :=
    hf.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h₂ : (S.card:ℝ) ≤ D.card + ((W.card:ℝ) + V.card) := by exact_mod_cast h₁
  change (W.card:ℝ) ≤ x at he
  linarith

end Bulk.Dock
