module

public import Bulk.WalkLimit

/-! # Choosing a routing scale and a positive expansion parameter -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Avenue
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
open Walk Basin
variable {z₁ z₂ : Point} {X : ℝ}


structure Tune (g p c : ℕ) (s C A H ε q y : ℝ) : Prop where
  base : Calibrated g p
  trials : Tail p c (share s C A H) ε
  pos : 0 ≤ ε
  small : (g:ℝ)^6 * (2*ε) ≤ 1/8
  unit : fine c q ≤ 1
  pay : fac (-y)+fine c q ≤ ENNReal.ofReal ε
  y_pos : 0 < y
  q_pos : 0 < q
  half : q ≤ 1/2

lemma tune (s C A H : ℝ) : ∃ (g p c : ℕ) (ε q y : ℝ), Tune g p c s C A H ε q y := by
  obtain ⟨g,p,hg⟩ := calibrated
  have hg₀ : 0 < g := by have := hg.bpos;omega
  let ε := min 1 (1/(16*(g:ℝ)^6))
  have he : 0 < ε := by unfold ε;positivity
  have hm : ε ≤ 1 := min_le_left ..
  have hε : (g:ℝ)^6 * (2*ε) ≤ 1/8 := by
    have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 16*(g:ℝ)^6)).mp
      (show ε ≤ 1/(16*(g:ℝ)^6) from min_le_right ..)
    linarith
  obtain ⟨c,hc,ht⟩ := trials_exist p (share_pos s C A H) (min_le_right ..) he
  have hc₀ : (0:ℝ) < ((4*c:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*c by omega)
  let q := min (1/2) (ε/(6*((4*c:ℕ):ℝ)))
  have hq : 0 < q := by unfold q;positivity
  have hq' : fine (4*c) q ≤ ENNReal.ofReal (ε/2) := by
    rw [fine,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hc₀.le]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 6*((4*c:ℕ):ℝ))).mp
      (show q ≤ ε/(6*((4*c:ℕ):ℝ)) from min_le_right ..)
    linarith
  let y := 2/ε
  have hy : 0 < y := by unfold y;positivity
  have hy' : fac (-y) ≤ ENNReal.ofReal (ε/2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (by positivity : 0 ≤ ε/2)
    have h₂ : y*(ε/2) = 1 := by unfold y;field_simp
    nlinarith
  refine ⟨g,p,4*c,ε,q,y,hg,ht,he.le,hε,hq'.trans (ENNReal.ofReal_le_one.mpr (by linarith)),
    (add_le_add hy' hq').trans ?_,hy,hq,min_le_left ..⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end Bulk.Avenue
