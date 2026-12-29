module

public import Bulk.WalkRisk

/-! # The entire marked toll costs at most one copy of the block volume -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane Yard Quay Wire Filter Topology
variable {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
    {W : Finset (Fin n)} {O : Point → Space} {I : Finset Point}
variable {F : Risk n j}


def costs (g p f : ℕ) (ε : ℝ) (K : ℝ≥0∞) (F : Risk n j) : Test n j :=
  fun W π P => ∑ I ∈ (region g f).powerset, toll g p f ε I * Due K F I W π P

lemma Event.costs (he : Event F) (g p f : ℕ) (ε : ℝ) (K : ℝ≥0∞) :
    Detect (Walk.costs g p f ε K F) :=
  fun W π => Finset.measurable_fun_sum _ fun I _ => (he.due K I W π).const_mul _

lemma control (he : Event F) (hg : 1 ≤ g) (hp : 0 ≤ ε) (hp' : (g:ℝ)^6 * (2*ε) ≤ 1/8)
    (hk : V+K ≤ ENNReal.ofReal ε)
    (hf : ∀ I ⊆ region g f, mean hv hL T α (Loss F I) ≤ V^I.card * U) (p : ℕ) :
    mean hv hL T α (costs g p f ε K F) ≤ ENNReal.ofReal (p*vol g f) * U := by
  unfold costs
  rw [linear hv hL T α (toll g p f ε) (region g f).powerset (Due K F) (he.due K)]
  refine le_trans ?_ (mul_le_mul_left (toll_small hg hp hp' f p) U)
  rw [sum_mul]
  refine sum_le_sum fun I hi => ?_
  rw [mul_assoc,ENNReal.ofReal_pow hp]
  refine mul_le_mul_right ((failure he I (fun S hs => hf S (hs.trans (mem_powerset.mp hi))) K).trans ?_) _
  gcongr

end Bulk.Walk
