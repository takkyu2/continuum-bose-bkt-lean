module

public import Bulk.BreakersTotal

/-! # Designating a path of k links on a cycle longer than k -/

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

def take (k : ℕ) (π : Perm ι) (i : ι) (X : ι → Leg j) : Paths k j :=
  fun u => X (path π i u.val)

def ids (k : ℕ) (π : Perm ι) (i : ι) := (range k).image (path π i)

def others (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) (X : ι → Leg j) :=
  ∑ a : Fin k, ∑ w, if w ∈ ids k π i then 0 else G.E (take k π i X a) (X w)

def due (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) (X : ι → Leg j) :=
  pairSum G.E (take k π i X) + others G k π i X

def lift (G : Model (Leg j)) (F : Paths k j → Space → ℝ≥0∞) (π : Perm ι) (i : ι)
    (X : ι → Leg j) :=
  if k < (orbit π i).card then fac (due G k π i X) * F (take k π i X) (X (path π i k) 0)
  else 0

def charge (G : Model (Leg j)) (F : Paths k j → Space → ℝ≥0∞) (π : Perm ι)
    (X : ι → Leg j) := ∑ i, lift G F π i X

lemma others_nn (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) (X : ι → Leg j) :
    0 ≤ others G k π i X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact le_rfl;exact G.pos _ _

lemma due_nn (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) (X : ι → Leg j) :
    0 ≤ due G k π i X := add_nonneg (pairSum_nonneg G.pos _) (others_nn ..)

omit [DecidableEq ι] [Fintype ι] in
lemma take_meas (k : ℕ) (π : Perm ι) (i : ι) : Measurable (take (j:=j) k π i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma due_meas (G : Model (Leg j)) (k : ℕ) (π : Perm ι) (i : ι) :
    Measurable (due G k π i) := by
  have hm : Measurable (pairSum (ι:=Fin k) G.E) := BoseGas2D.Gas.measurable_pairSum G.pair
  refine (hm.comp (take_meas _ _ _)).add (measurable_fun_sum _ fun a _ =>
    measurable_fun_sum _ fun w _ => ?_)
  by_cases hw : w ∈ ids k π i
  · simp only [hw,↓reduceIte];exact measurable_const
  simp only [hw,↓reduceIte]
  exact G.pair.comp (f:=fun X => (take k π i X a,X w))
    (((measurable_pi_apply _).comp (take_meas _ _ _)).prodMk (measurable_pi_apply _))

lemma lift_meas (G : Model (Leg j)) (hf : Measurable (Function.uncurry F)) (π : Perm ι) (i : ι) :
    Measurable (lift G F π i) := by
  unfold lift
  split
  · exact (fac_meas.comp (due_meas _ _ _ _)).mul
      (Anchor.apply₂ hf (take_meas _ _ _) (by fun_prop))
  exact measurable_const

lemma charge_meas (G : Model (Leg j)) (hf : Measurable (Function.uncurry F)) (π : Perm ι) :
    Measurable (charge G F π) :=
  measurable_fun_sum _ fun i _ => lift_meas G hf π i

lemma first (h : k < (orbit r₀ i₀).card) : Sail.Start r₀ k {i₀} i₀ :=
  ⟨mem_singleton_self _,fun _ hr he ha =>
    h.not_ge ((Sail.short_of_return hr (mem_singleton.mp ha)).trans he)⟩

def lay (h : k < (orbit r₀ i₀).card) : Deck.Map ι k 1 :=
  ⟨fun p => path r₀ i₀ p.2.val,fun a b he => Prod.ext (Subsingleton.elim _ _)
    (Fin.ext (Sail.distinct (first h) (first h)
      (Nat.le_of_lt_succ a.2.isLt) (Nat.le_of_lt_succ b.2.isLt) he).2)⟩

lemma follows (h : k < (orbit r₀ i₀).card) : Follows (lay h) r₀ :=
  fun _ u => (Sail.step r₀ i₀ u.val).symm

lemma begins (h : k < (orbit r₀ i₀).card) : Deck.first (lay h) 0 = i₀ :=
  Sail.zero r₀ i₀

end Bulk.Fairway
