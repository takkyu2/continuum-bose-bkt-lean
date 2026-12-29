module

public import Bulk.FairwayTake

/-! # Reducing a sum over roots to a sum over ordered injections -/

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

def entry (G : Model (Leg j)) (F : Paths k j → Space → ℝ≥0∞)
    (e : Deck.Map ι k 1) (π : Perm ι) (X : ι → Leg j) :=
  flag (Follows e π) * lift G F π (Deck.first e 0) X

lemma entry_meas (G : Model (Leg j)) (hf : Measurable (Function.uncurry F))
    (e : Deck.Map ι k 1) (π : Perm ι) : Measurable (entry G F e π) :=
  measurable_const.mul (lift_meas G hf π _)

lemma lay_sum (G : Model (Leg j)) (F : Paths k j → Space → ℝ≥0∞) (π : Perm ι) (X : ι → Leg j) :
    charge G F π X ≤ ∑ e : Deck.Map ι k 1, entry G F e π X := by
  have he (i : ι) : lift G F π i X ≤ ∑ e : Deck.Map ι k 1,
      if Deck.first e 0 = i then entry G F e π X else 0 := by
    by_cases h : k < (orbit π i).card
    · refine le_trans ?_ (single_le_sum (f:=fun e : Deck.Map ι k 1 =>
        if Deck.first e 0 = i then entry G F e π X else 0)
        (fun _ _ => zero_le) (mem_univ (lay h)))
      rw [ite_eq_left (begins h),entry,flag,ite_eq_left (follows h),one_mul,begins]
    rw [lift,ite_eq_right h];exact zero_le
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_comm]
  simp

lemma reduce (G : Model (Leg j)) (hf : Measurable (Function.uncurry F))
    (hn : n = 1*(k+1)+p) :
    part G n (charge G F) ≤
      (n ! : ℝ≥0∞)⁻¹ * ∑ e : Deck.Map (Fin n) k 1, ∑ σ : Perm (Back 1 p),
        ∫⁻ Y, Shore.dens G.M G.E (Deck.join e hn σ) Y *
            lift G F (Deck.join e hn σ) (Deck.first e 0) Y ∂Measure.pi fun _ => G.μ := by
  refine (part_mono G (fun π X => lay_sum G F π X)).trans ?_
  rw [← part_sum G n (entry G F) univ (fun e _ => entry_meas G hf e)]
  simp only [part,← mul_sum]
  refine mul_le_mul_right (sum_le_sum fun e _ => ?_) _
  let g (π : Perm (Fin n)) := ∫⁻ Y, Shore.dens G.M G.E π Y *
      lift G F π (Deck.first e 0) Y ∂Measure.pi fun _ => G.μ
  refine le_trans ?_ (Deck.sum_follows e hn g)
  refine sum_le_sum fun π _ => ?_
  by_cases h : Follows e π
  · simp only [entry,flag,h,↓reduceIte,one_mul,g,le_refl]
  simp [entry,flag,h]

lemma follows_join (e : Deck.Map (Fin n) (k+1) 1) (hn : n = 1*(k+1+1)+p)
    (σ : Perm (Back 1 p)) : Follows e (Deck.join e hn σ) := fun i u => Deck.join_left σ (i,u)

lemma take_eq (he : Follows e π) (Y : Paths n j) :
    take (k+1) π (Deck.first e 0) Y = Harbor.part e Y 0 := by
  funext u
  exact congrArg Y (Deck.follows_path he 0 u.castSucc).symm

lemma address (he : Follows e π) (hn : n = 1*(k+1+1)+p)
    (w : Front (k+1) 1 ⊕ Fin (1+p)) :
    Harbor.line e hn w ∈ ids (k+1) π (Deck.first e 0) ↔ ∃ i, w = .inl i := by
  have ha (u : Fin (k+1)) : Harbor.line e hn (.inl (0,u)) = path π (Deck.first e 0) u.val :=
    Deck.follows_path he 0 u.castSucc
  constructor
  · intro h
    obtain ⟨r,hr,hp⟩ := mem_image.mp h
    exact ⟨(0,⟨r,mem_range.mp hr⟩),(Harbor.line e hn).injective
      (hp.symm.trans (ha ⟨r,mem_range.mp hr⟩).symm)⟩
  rintro ⟨⟨i,u⟩,rfl⟩
  rw [Subsingleton.elim i 0,ha]
  exact mem_image.mpr ⟨_,mem_range.mpr u.isLt,rfl⟩

end Bulk.Fairway
