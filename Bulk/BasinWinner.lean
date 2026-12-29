module

public import Bulk.BasinSlab

/-! # An interior maximizer for a bounded negative tilt -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Basin
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Bay Cove Half Shoal Lagoon Inlet Current
open scoped ENNReal Nat
variable {v W : Space → ℝ≥0∞} {f : Space → ℝ} {o p : Space} {L T s t h a b c d ε R x y z : ℝ}
    {n j k m i q N : ℕ} {U V K M : ℝ≥0∞} {Z Y : ℕ → ℝ≥0∞}

structure Winner (x a : ℝ) (N n : ℕ) (Y : ℕ → ℝ≥0∞) : Prop where
  pos : 0 < a
  slope : 8*a ≤ x
  cap : n ≤ 2*N
  high : ∀ j ≤ 2*N, paid x a N Y j ≤ paid x a N Y n

lemma Winner.pull (w : Winner x a N n Y) (hj : j ≤ 2*N) :
    Y j ≤ fac (price x a N n - price x a N j) * Y n := by
  apply (ENNReal.mul_le_mul_iff_right (fac_pos (price x a N j)).ne' (fac_fin _)).mp
  rw [← mul_assoc,fac_mul,show price x a N j + (price x a N n - price x a N j) = price x a N n by ring]
  exact w.high _ hj

lemma Winner.tilted (w : Winner x a N n Y) (hj : j ≤ n+k) (hk : n+k ≤ 2*N) :
    fac (j*x) * Y j ≤ fac ((n+k:ℕ)*x-8*a*k) * Y n := by
  have h₁ := (slopes w.slope hj N).2
  have h₂ := (slopes w.slope (show n ≤ n+k by omega) N).1
  refine le_trans (mul_le_mul_right (w.pull (hj.trans hk)) _) ?_
  rw [← mul_assoc,fac_mul]
  refine mul_le_mul_left (fac_le.mpr ?_) _
  push_cast at *
  linarith

lemma Winner.limit (w : Winner x a N n Y) (hj : j ≤ n) :
    fac (j*x) * Y j ≤ fac (n*x)*Y n := by
  simpa using w.tilted (k:=0) hj w.cap

lemma Winner.range (w : Winner x a N n Y) (v : Slab x a N Z)
    (hu : ∀ j, Y j ≤ Z j) (hl : fac (-(a*N))*Z N ≤ Y N)
    (hN : 4 ≤ N) (hk : 2*k ≤ N) : 2 ≤ n ∧ n+k ≤ 2*N := by
  have hh := w.high N (by omega)
  rw [paid_zero] at hh
  have he : fac (-(a*N))*Z N ≤ paid x a N Z n :=
    hl.trans (hh.trans (mul_le_mul_right (hu n) _))
  have clamp (d : ℝ) (h : fac (8*a*d)*paid x a N Z n ≤ Z N) : 8*d ≤ N := by
    have hm := le_trans (mul_le_mul_right he _) h
    rw [← mul_assoc,fac_mul] at hm
    have hl' : fac (8*a*d + -(a*N)) ≤ fac 0 := by
      apply (ENNReal.mul_le_mul_iff_left v.mass.ne' v.fin).mp
      rwa [fac_zero,one_mul]
    apply le_of_mul_le_mul_left _ w.pos
    linarith [fac_le.mp hl']
  have h₁ : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₂ : 2*(k:ℝ) ≤ N := by exact_mod_cast hk
  rcases le_total n N with hn|hn
  · have h := clamp _ (v.left_tail hn)
    constructor
    · exact_mod_cast (show (2:ℝ) ≤ n by linarith)
    · omega
  have h := clamp _ (v.right_tail hn w.cap)
  exact ⟨by omega,by exact_mod_cast (show (n:ℝ)+k ≤ 2*N by linarith)⟩

end Bulk.Basin
