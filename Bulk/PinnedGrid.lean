module

public import Bulk.PinnedBound

/-! # Recovering a fixed fraction of the physical volume in every winding event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

variable [NeZero X.N] [NeZero n] {W : Mix n j}

def threshold (b m : ℕ) (D L : ℝ) := (m:ℝ) * (L/((b:ℝ)*D))^3

theorem box (hc : Calibrated b m) (h : Good X H j) (hv : IsRepulsive X.v)
    (hp : 0 < p) (hc' : Sieve.Fine b p) (ht : Tail m (4*X.M₁) (Turn.rate X) p)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hα : 0 ≤ X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) {r D : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj)
    (hs : X.s ≤ D) :
    ∀ E : Event, bound E X.L (gridKernel (ι := Fin n) (energy X.v X.L X.m) X.h J)
      (threshold b m D X.L) (4*m) := by
  intro E
  have hb : 1 < b := lt_of_lt_of_le (by decide : 1 < 24) hc.bpos
  let k := Nat.log b X.N
  have hN : 0 < X.N := NeZero.pos _
  have hd : Demand X b m k p := ⟨hc,Nat.pow_log_le_self b (by omega),hp,ht⟩
  have hk := isDominated_gridKernel (ι := Fin n) hv.measurable X.L (one_div_pos.mpr hT) X.m J
  rw [← hh] at hk
  refine (on_grid E hd h hv hc' hw hα hα' hT hj hh hr hf).mono hk ?_
  have hD := h.side.trans_le hs
  have hr : (X.N:ℝ) ≤ (b:ℝ)^k*b := by
    have h1 : X.N ≤ b^(k+1) := (Nat.lt_pow_succ_log_self hb X.N).le
    rw [pow_succ] at h1
    exact_mod_cast h1
  have hl : X.L/((b:ℝ)*D) ≤ (b:ℝ)^k := by
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    exact mul_le_mul hr hs h.side.le (by positivity)
  rw [vol,← pow_mul,Nat.mul_comm, pow_mul,threshold]
  have : 0 < X.s := h.side
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold Par.L; positivity) hl 3) (by positivity)

end Bulk.Pinned
