module

public import Bulk.StraitPhysical

/-! # Counting every separated long contact once for each path offset -/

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

open Marina (Apart)

lemma same (π : Perm ι) (i : ι) (l : ℕ) :
    orbit π (path π i l) = orbit π i :=
  Tag.orbit_eq ((BoseGas2D.Gas.Tag.mem ..).mpr (Sail.cycle π l i))

lemma far (a : Fin k) (h : Apart r₀ k (path r₀ i₀ a.val) w₀) : w₀ ∉ ids k r₀ i₀ := by
  intro hw
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
  replace hl := mem_range.mp hl
  rcases lt_trichotomy a.val l with h'|h'|h'
  · exact h.2.2.2.1 (Sail.on_trail.mpr ⟨l-a.val,by omega,by omega,by
      rw [← Sail.add];congr;omega⟩)
  · exact h.2.2.1 (congrArg (path r₀ i₀) h')
  exact h.2.2.2.2 (Sail.on_trail.mpr ⟨a.val-l,by omega,by omega,by
    rw [← Sail.add];congr;omega⟩)

def closeCost (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i w : ι) (X : ι → Leg j) :=
  ∑ a : Fin k, if Apart π k (path π i a.val) w then G.E (take k π i X a) (X w) else 0

lemma distance (G : Model (Leg j)) (hk : q ≤ k) (h : k < (orbit r₀ i₀).card)
    (X : ι → Leg j) :
    ∑ w, closeCost G k r₀ i₀ w X ≤
      debt G (take k r₀ i₀ X) X - Shore.total q (field G (take k r₀ i₀ X)) r₀ X := by
  rw [le_sub_iff_add_le,past_debt G h,Shore.total,← sum_add_distrib]
  rw [show univ \ ids k r₀ i₀ = univ.filter (fun w => w ∉ ids k r₀ i₀) by ext;simp,
    sum_filter]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : (orbit r₀ w).card ≤ q
  · have he : w ∉ ids k r₀ i₀ := by
      intro hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      rw [same] at hw
      omega
    have ha (a : Fin k) : ¬ Apart r₀ k (path r₀ i₀ a.val) w :=
      fun h' => h'.2.1.not_ge (hw.trans hk)
    simp [closeCost,ha,Shore.score,hw,he]
  rw [Shore.score,ite_eq_right hw,add_zero]
  by_cases he : w ∈ ids k r₀ i₀
  · have ha (a : Fin k) : ¬ Apart r₀ k (path r₀ i₀ a.val) w := fun h' => far a h' he
    simp [closeCost,ha,he]
  rw [ite_eq_left he]
  exact sum_le_sum fun a _ => by
    split
    · exact (G.symm ..).le
    exact G.pos ..

def each (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) (X : ι → Leg j) :=
  ∑ w, flag (Apart π k i w) * ENNReal.ofReal (G.E (X i) (X w))

lemma each_le (G : Model (Leg j)) (hk : q ≤ k) (h : k < (orbit r₀ i₀).card)
    (X : ι → Leg j) :
    ∑ a : Fin k, each G k r₀ (path r₀ i₀ a.val) X ≤
      ENNReal.ofReal (debt G (take k r₀ i₀ X) X - Shore.total q (field G (take k r₀ i₀ X)) r₀ X) := by
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal (distance G hk h X))
  have he (w : ι) (a : Fin k) :
      0 ≤ if Apart r₀ k (path r₀ i₀ a.val) w then G.E (take k r₀ i₀ X a) (X w) else 0 := by
    split
    · exact G.pos ..
    exact le_rfl
  unfold closeCost
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => sum_nonneg fun a _ => he w a)]
  unfold each
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => he w a)]
  exact sum_congr rfl fun a _ => by
    by_cases h : Apart r₀ k (path r₀ i₀ a.val) w <;> simp [h,flag,take]

omit [DecidableEq ι] in
lemma counting (π : Perm ι) (k : ℕ) (F : ι → ℝ≥0∞) :
    ∑ i, ∑ a : Fin k, F (path π i a.val) = k * ∑ i, F i := by
  rw [sum_comm]
  simp_rw [path,Equiv.sum_comp]
  simp

end Bulk.Strait
