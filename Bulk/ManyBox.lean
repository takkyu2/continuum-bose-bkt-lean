module

public import Bulk.ManyGrid
public import Bulk.SurgeDecay
public import Bulk.ManyGrow

/-! # Rank statistics — Choosing the geometric height after fixing the physical box -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Many

open Flock (ranked ranked_nn powerR_sum ProgramR)
open Surge
variable {zRank : ℕ} [NeZero zRank]

open MeasureTheory Set Classical Block Route Survive Turn Pinned
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

variable [NeZero X.N] [NeZero n] {W : Mix n j}

lemma grid_rescale {L t a A e E : ℝ} {n : ℕ} {D : Event} {K : Tag.Kernel n}
    (h : rankBound zRank D L K A (A*e)) (hK : IsDominated t K)
    (ha : 0 ≤ a) (hh : a ≤ A) (he : e ≤ E) : rankBound zRank D L K a (a*E) := by
  have hn := mass_nn D L hK (show ∀ π, 0 ≤ ranked zRank π from ranked_nn zRank)
  have hZ := mass_nn Set.univ L hK (fun _ => zero_le_one)
  unfold rankBound at h ⊢
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg hZ ha)
  rcases le_total (mass D L K (fun _ => 1)) (mass Set.univ L K (fun _ => 1)*e) with h2|h2
  · linarith only [h1,hn,mul_le_mul_of_nonneg_right h2 ha]
  · linarith only [h,h1,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h2)]

theorem inscribe (hc : Calibrated b m) (h : Good X H j) (hv : IsRepulsive X.v)
    (hp : 0 < p) (hc' : ∀ t ≥ k, ProgramR zRank b m t ∧ Sound b t p) (ht : Tail m (4*X.M₁) (Turn.rate X) p)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hα : 0 ≤ X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) {r D : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj)
    (hs : X.s ≤ D) (hlarge : (b:ℝ)^(height k) * D ≤ X.L) :
    ∀ E : Event, rankBound zRank E X.L (gridKernel (ι := Fin n) (energy X.v X.L X.m) X.h J)
      (quota b m D X.L) (quota b m D X.L * shock (X.L/basis b D)) := by
  intro E

  have hb : 2 ≤ b := (show 2 ≤ 24 by decide).trans hc.bpos
  have hb' : 1 < b^22 := one_lt_pow₀ hb (by decide)
  let t := Nat.log (b^22) X.N
  have hN : 0 < X.N := NeZero.pos _
  have hD := h.side.trans_le hs
  have hfit : b^(height t) ≤ X.N := by
    rw [height_eq,pow_mul]
    exact Nat.pow_log_le_self (b^22) hN.ne'
  have hN' : X.N < (b^22)^(t+1) := Nat.lt_pow_succ_log_self hb' X.N
  have ht₀ : k ≤ t := by
    by_contra! he
    have hu : X.N < b^(height k) := by
      rw [height_eq,pow_mul]
      exact hN'.trans_le (Nat.pow_le_pow_right (by omega) he)
    have hw : (X.N:ℝ) < (b:ℝ)^(height k) := by exact_mod_cast hu
    exact (not_lt_of_ge hlarge) ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg X.N)).trans_lt
      (mul_lt_mul_of_pos_right hw hD))
  obtain ⟨hh₁,hh₂⟩ := hc' t ht₀
  have hd : Precise zRank X b m t p := ⟨⟨hc,hfit,hp,ht⟩,hh₁,hh₂⟩
  have hk := isDominated_gridKernel (ι := Fin n) hv.measurable X.L (one_div_pos.mpr hT) X.m J
  rw [← hh] at hk
  have hr' : (X.N:ℝ) ≤ (b:ℝ)^(height t)*(b:ℝ)^22 := by
    rw [pow_succ,← pow_mul,← height_eq] at hN'
    exact_mod_cast hN'.le
  have hl : X.L/basis b D ≤ (b:ℝ)^(height t) := by
    rw [basis,div_le_iff₀ (by positivity),← mul_assoc]
    exact mul_le_mul hr' hs h.side.le (by positivity)
  have hn : 0 ≤ X.L/basis b D := by unfold Par.L basis;have := h.side;positivity
  refine grid_rescale (on_grid E hd h hv hw hα hα' hT hj hh hr hf) hk
    (by unfold quota;positivity) ?_ (bill_extent hb hh₁.1 hn hl)
  rw [quota,stake,vol,← pow_mul,Nat.mul_comm 3 _,pow_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hl 3) (Nat.cast_nonneg _)) (by norm_num)

end Bulk.Many
