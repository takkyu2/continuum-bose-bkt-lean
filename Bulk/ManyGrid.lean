module

public import Bulk.ManyTrace
public import Bulk.PinnedBound
public import Bulk.TurnCost

/-! # Rank statistics — The conditional comparison on a finite time grid -/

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

def rankBound (zRank : ℕ) [NeZero zRank] (D : Event) (L : ℝ) (K : Tag.Kernel n) (a c : ℝ) :=
  mass D L K (fun _ => 1) * a ≤
    mass D L K (ranked zRank) + mass Set.univ L K (fun _ => 1) * c

omit [NeZero zRank] in
lemma Precise.cost {N : ℕ} [NeZero X.N] (h : Precise zRank X b m k p)
    {Z : ℝ≥0∞} {f : ProfileSum N X.N}
    (hr : ∀ V, ∑ π, f π V ≤ Z * ENNReal.ofReal (p^V.card)) :
    ∑ U ∈ (region b (height k)).powerset, levy b m k p U * ∑ π, f π (U.image (embed X.N)) ≤
      Z * ENNReal.ofReal (stake b m k * bill b k) := by
  refine le_trans ?_ (mul_le_mul_right (h.sound.small m) Z)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have he : (U.image (embed X.N)).card = U.card :=
    Finset.card_image_of_injOn ((embed_inj h.fits).mono (Finset.mem_powerset.mp hU))
  rw [mul_left_comm Z]
  refine mul_le_mul_right ?_ _
  simpa only [he] using hr (U.image (embed X.N))

variable [NeZero X.N] [NeZero n] {W : Mix n j}

theorem on_grid (D : Event) (hd : Precise zRank X b m k p) (h : Good X H j) (hv : IsRepulsive X.v)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hα : 0 ≤ X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) {r : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj) :
    rankBound zRank D X.L (gridKernel (ι := Fin n) (energy X.v X.L X.m) X.h J) (stake b m k) (stake b m k * bill b k) := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L;have := h.side;positivity
  have ht := invoice D hv.measurable hw h hd hT J
  have hf' := trace_rare h hv hd.pos hw hT hj hh hr hf
  have he (V) := (Finset.sum_le_sum fun π _ => ptrace_le D X W T J π V).trans (hf' V)
  have hh' := ht.trans (add_le_add le_rfl (hd.cost he))
  have hn (π : Perm (Fin n)) : 0 ≤ ranked zRank π := ranked_nn _ _
  have hk := isDominated_gridKernel (ι := Fin n) hv.measurable X.L (one_div_pos.mpr hT) X.m J
  rw [← hh] at hk
  have hn1 := mass_nn D X.L hk hn
  have hn2 := mass_nn Set.univ X.L hk (fun _ => zero_le_one)
  have hst := stake_nn b m k
  have hbi : 0 ≤ bill b k := by unfold bill;positivity
  rw [trace_total D hv.measurable hw h hα hα' hT hj hh,
    trace_mass D hv.measurable hw h hα hα' hT hj hh hn,
    grid_total hw h hv hα hα' hT hj hh,
    ← ENNReal.ofReal_mul (mass_nn D X.L hk (fun _ => zero_le_one)),
    ← ENNReal.ofReal_mul hn2,← ENNReal.ofReal_add hn1 (by positivity)] at hh'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh'

end Bulk.Many
