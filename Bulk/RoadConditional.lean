module

public import Bulk.RoadFour

/-! # Probability of simultaneous shortages conditional on a grid configuration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Road
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Filter Topology Current Shoal Inward Cabin
open Bay (Paths)
open Cove Porch Sail Basin Quay
open BoseGas2D.Gas (orbit)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T} {O : Fin m → Space} {Y : Paths n j}
    {S : Finset ι} {X : ι → Space}
variable {π : Perm (Fin n)} {i w' : Fin n} {N : ℝ}
open Gate Wire
variable {F : Fin n → Space} {I W : Finset (Fin n)} {P : Finset (Fin m)} {o : Space}


structure Prices (R b D M α N u B C : ℝ) (m : ℕ) : Prop where
  degree : 0 < D
  target : m*M ≤ B
  many : 24*B ≤ N*α
  hot : C*packing R b ≤ D*N
  marks : Real.exp 1*(u*α) + B ≤ C
  collision : Real.exp 1*(u*α^2) ≤ B

lemma conditional (ho : Cane.Separated L A O) (ha : 0 < A)
    (hb : 0 < b) (hr : b ≤ R) (hl : b ≤ L)
    (hR : 5*r+3*R ≤ 2*A) (hg : 3*R+b ≤ 2*A) (hs : s ≤ R)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hk : k*α ≤ 1/2)
    (hp : Prices R b D M α N u B C m)
    (he : Available L h R A r s H b (2*N) u O k π Y) :
    chance (markWeight α) (Few L h R r s H b D M O k π Y) ≤
      (3+2^m)*Real.exp (-B) := by
  obtain ⟨hu,I,hi,he⟩ := he
  have hw := Sail.law (ι:=Fin n) hα hα'
  have ht := four hw fun W => failures ho ha hp.degree hb hr hl hi hp.hot hR hs
    (fun i hi => (he i hi).1) (fun i hi => (he i hi).2) hp.target (W:=W)
  have hx (i) (hi : i ∈ I) : ∃ l, torusNorm L (start Y i-O l) < 3*R := by
    obtain ⟨l,hl⟩ := (he i hi).1
    exact ⟨l,by linarith [hl.2.1]⟩
  have hy (i) (hi : i ∈ I) : ∃ l, torusNorm L (stop π Y k i-O l) < 3*R := by
    obtain ⟨l,hl⟩ := (he i hi).1
    exact ⟨l,Gate.near hl hs⟩
  have hz (i) (hi : i ∈ I) : k < (orbit π i).card := by
    obtain ⟨l,hl⟩ := (he i hi).1
    exact hl.1
  have hu' : population L A O (stop π Y k) ≤ u := (pop_stop ..).trans_le hu
  have hm := Watch.crowd hw (pool L A O (stop π Y k)) C
  have h₁ := erasures hw hb ho ha hg hx (fun i hi l hl h => ((he l hl).2 i hi h.symm).1) hu (2*B)
  have h₂ := erasures hw hb ho ha hg hy (fun i hi l hl h => ((he l hl).2 i hi h.symm).2) hu' (2*B)
  refine ht.trans ((add_le_add hm (add_le_add h₁ (add_le_add h₂
    (thin_bound hz hα hα' hk L R N (5*B) O (stop π Y k))))).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((pool_cap ho ha (stop π Y k)).trans hu') hα) (Real.exp_pos 1).le
  have h₄ : Real.exp (Real.exp 1 * (u*α^2) - 2*B) ≤ Real.exp (-B) :=
    Real.exp_le_exp.mpr (by linarith [hp.collision])
  rw [show (3+(2:ℝ)^m)*Real.exp (-B) =
    Real.exp (-B) + (Real.exp (-B) + (Real.exp (-B) + 2^m*Real.exp (-B))) by ring]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [h₃,hp.marks]))
    (add_le_add h₄ (add_le_add h₄
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hp.many])) (by positivity))))

end Bulk.Road
