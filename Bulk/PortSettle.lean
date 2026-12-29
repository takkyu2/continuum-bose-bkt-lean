module

public import Bulk.QuayRemove
public import Bulk.QuayLost

/-! # Simultaneous separation and confinement of real strings -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Port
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
open Inlet Cut Unfold
open Harbor Filter Topology
open Anchor Mast Cane
open BoseGas2D.Gas (orbit)
variable {u B y D : ℝ}
open Quay
variable {π : Perm (Fin n)} {R₀ : ℝ}

def Good (L R b s x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :=
  ∃ S : Finset (Fin n), x ≤ S.card ∧
    (∀ i ∈ S, k+1 < (orbit π i).card ∧ At L R O (Y i 0) ∧
      torusNorm L (Y (path π i (k+1)) 0-Y i 0) < s ∧
      (∀ t : Fin (k+1), ∀ u, torusNorm L (Y (path π i t.val) u-Y i 0) ≤ s) ∧
      ∀ l ∈ S, i ≠ l → b ≤ torusNorm L (Y l 0-Y i 0) ∧
        b ≤ torusNorm L (Y (path π l (k+1)) 0-Y (path π i (k+1)) 0)) ∧
    ∃ U ⊆ S, S.card ≤ (2*(k+1)+1)*U.card ∧ ∀ i ∈ U, ∀ l ∈ U, ∀ r t : ℕ, r ≤ k+1 → t ≤ k+1 →
      path π i r = path π l t → i = l ∧ r = t

def loss (L R b s x : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) : ℝ≥0∞ :=
  if Good L R b s x O k π Y then 0 else 1

lemma keep (hr : R₀ ≤ R) (hx : 2*x ≤ y)
    (h : Dock.Suitable L R₀ b s y O (k+1) π (Harbor.head Y))
    (he : ((mobile L R s O k π Y).card:ℝ) ≤ x) :
    Good L R b s x O k π Y := by
  obtain ⟨S,hS,hp,_⟩ := h
  let W := mobile L R s O k π Y
  let D := S \ W
  have hd : D ⊆ S := sdiff_subset
  obtain ⟨U,hu,hc,hg⟩ := Dock.greedy (π:=π) (S:=D) (k:=k+1) (fun i hi => (hp _ (hd hi)).1)
  refine ⟨D,?_,?_,U,hu,hc,fun i hi l hl _ _ => distinct (hg _ hi) (hg _ hl)⟩
  · have hf := card_le_card (show S ⊆ D ∪ W from fun i hi => by
      by_cases e : i ∈ W
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩))
    have h₁ : (S.card:ℝ) ≤ D.card + (W.card:ℝ) := by exact_mod_cast hf.trans (card_union_le _ _)
    change (W.card:ℝ) ≤ x at he
    linarith
  intro i hi
  obtain ⟨hl,⟨a,ha⟩,hs,hb⟩ := hp i (hd hi)
  have ho : At L R O (Y i 0) := ⟨a,inside_mono ha (by linarith)⟩
  refine ⟨hl,ho,hs,?_,fun l he => hb l (hd he)⟩
  intro t u
  by_contra! he'
  apply (mem_sdiff.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,hl,?_,.inl ⟨t,u,?_⟩⟩
  · simpa [path] using ho
  simpa [path] using he'

lemma split (hr : R₀ ≤ R) (hx : 2*x ≤ y)
    (L b s : ℝ) (O : Fin m → Space) (k : ℕ) (π : Perm (Fin n)) (Y : Paths n j) :
    loss L R b s x O k π Y ≤ fac 0 * Quay.lift (Dock.lost L R₀ b s y O (k+1)) π Y +
      many L R s O k x π Y := by
  simp only [fac,Real.exp_zero,ENNReal.ofReal_one,one_mul,loss,Quay.lift,Dock.lost,many,Deck.flag]
  split
  · exact zero_le
  rename_i hb
  split
  · rename_i h
    rw [if_pos (le_of_not_ge (fun e => hb (keep hr hx h e)))]
    exact le_add_left le_rfl
  exact le_add_right le_rfl

end Bulk.Port
