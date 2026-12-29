module

public import Bulk.StraitBook

/-! # Summing over the marked labels without multiplicity -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Strait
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
    {v : Space → ℝ≥0∞} {L T β t s h d b x R H c δ θ C ε α η K I B M u : ℝ}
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

open Fairway (take ids others due)
open BoseGas2D.Gas.Tag (mapped card_block)
variable {A : ℕ} {D : Paths (i+1) j} {X₀ : Paths k j}

lemma labels {α : Type} [AddCommMonoid α] (h : k < (orbit r₀ i₀).card) (f : ι → α) :
    ∑ i ∈ ids k r₀ i₀, f i = ∑ a : Fin k, f (path r₀ i₀ a.val) := by
  rw [ids,sum_image,Fin.sum_univ_eq_sum_range (fun l => f (path r₀ i₀ l))]
  intro a ha b hb he
  exact (Sail.distinct (Fairway.first h) (Fairway.first h)
    (mem_range.mp ha).le (mem_range.mp hb).le he).2

lemma outside (h : k < (orbit r₀ i₀).card) (f : ι → ℝ) :
    (∑ i, f i) - (∑ a : Fin k, f (path r₀ i₀ a.val)) =
      ∑ i ∈ univ \ ids k r₀ i₀, f i := by
  rw [← labels h f,sub_eq_iff_eq_add]
  exact (sum_sdiff (subset_univ _) : _ + _ = _).symm

lemma external (G : Model (Leg j)) (h : k < (orbit r₀ i₀).card) (X : ι → Leg j) (z : Leg j) :
    (field G X - field G (take k r₀ i₀ X)) z =
      ∑ i ∈ univ \ ids k r₀ i₀, G.E z (X i) :=
  outside h (fun i => G.E z (X i))

lemma past_debt (G : Model (Leg j)) (h : k < (orbit r₀ i₀).card) (X : ι → Leg j) :
    debt G (take k r₀ i₀ X) X =
      ∑ i ∈ univ \ ids k r₀ i₀, field G (take k r₀ i₀ X) (X i) :=
  outside h (fun i => field G (take k r₀ i₀ X) (X i))

lemma debt_eq (G : Model (Leg j)) (h : k < (orbit r₀ i₀).card) (X : ι → Leg j) :
    debt G (take k r₀ i₀ X) X = others G k r₀ i₀ X := by
  rw [past_debt G h,others,sum_comm]
  have he : univ \ ids k r₀ i₀ = univ.filter (fun i => i ∉ ids k r₀ i₀) := by ext;simp
  rw [he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ids k r₀ i₀
  · simp [hi]
  simp only [hi,not_false_eq_true,↓reduceIte]
  exact sum_congr rfl fun _ _ => G.symm ..

lemma rest_nn (G : Model (Leg j)) (hk : k < i+1) (D : Paths (i+1) j) (z : Leg j) :
    0 ≤ rest G k D z := by
  have h : k < (orbit (finRotate (i+1)) 0).card := by
    rw [BoseGas2D.Gas.Tag.rotate,card_univ,Fintype.card_fin];exact hk
  rw [rest,head,external G h]
  exact sum_nonneg fun _ _ => G.pos ..

lemma rest_meas (G : Model (Leg j)) (k : ℕ) (D : Paths (i+1) j) :
    Measurable (rest G k D) := (field_meas G _).sub (field_meas G _)

end Bulk.Strait
