module

public import Bulk.TurnBound

/-! # Recovering a box of side comparable to the physical length -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn



open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}
open Cut Limit


variable [NeZero X.N] [NeZero n] {W : Mix n j}

def base (b m : ℕ) (D L : ℝ) := 2 * (m:ℝ) * (L/((b:ℝ)*D))^3

theorem grid (hc : Calibrated b m) (h : Good X H j) (hv : IsRepulsive X.v)
    (hp : 0 < p) (hc' : (b:ℝ)^6 * (2*p) ≤ 1/8) (ht : Tail m (4*X.M₁) (rate X) p)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hα : 0 ≤ X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) {r D : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj)
    (hs : X.s ≤ D) :
    Tag.z X.v X.L T X.m J (n := n) (fun _ => base b m D X.L) ≤
      Tag.z X.v X.L T X.m J (n := n) longest := by
  have hb : 1 < b := lt_of_lt_of_le (by decide : 1 < 24) hc.bpos
  let k := Nat.log b X.N
  have hN : 0 < X.N := NeZero.pos _
  have hd : Demand X b m k p := ⟨hc,Nat.pow_log_le_self b (by omega),hp,ht⟩
  refine le_trans ?_ (hd.bound h hv hc' hw hα hα' hT hj hh hr hf)
  rw [Tag.z_const hv.measurable hT,Tag.z_const hv.measurable hT]
  have hD := h.side.trans_le hs
  have hr : (X.N:ℝ) ≤ (b:ℝ)^k*b := by
    have h1 : X.N ≤ b^(k+1) := (Nat.lt_pow_succ_log_self hb X.N).le
    rw [pow_succ] at h1
    exact_mod_cast h1
  have hl : X.L/((b:ℝ)*D) ≤ (b:ℝ)^k := by
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    exact mul_le_mul hr hs h.side.le (by positivity)
  rw [vol,← pow_mul,Nat.mul_comm, pow_mul,base]
  have : 0 < X.s := h.side
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold Par.L; positivity) hl 3) (by positivity))) _

end Bulk.Turn
