module

public import Bulk.PinnedRaw
public import Bulk.PinnedTrace

/-! # A conditional cycle comparison on the actual time grid -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Pinned

open MeasureTheory Set Classical Block Route Survive Turn
open scoped ENNReal Nat
open Bulk.Cubic (Vertex)
open Cut Limit

variable {n j J : ℕ} {X : Par} {T H q p : ℝ} {b m k : ℕ}

def bound (D : Event) (L : ℝ) (K : Tag.Kernel n) (a c : ℝ) :=
  mass D L K (fun _ => 1) * a ≤ mass D L K longest + mass Set.univ L K (fun _ => 1) * c

lemma bound.mono {K : Tag.Kernel n} {L t a c a' : ℝ} {D : Event}
    (h : bound D L K a c) (hK : IsDominated t K) (ha : a' ≤ a) : bound D L K a' c :=
  (mul_le_mul_of_nonneg_left ha (mass_nn D L hK fun _ => zero_le_one)).trans h

variable [NeZero X.N] [NeZero n] {W : Mix n j}

theorem on_grid (D : Event) (hd : Demand X b m k p) (h : Good X H j) (hv : IsRepulsive X.v)
    (hp : Sieve.Fine b p)
    (hw : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (p/16) G (W G))
    (hα : 0 ≤ X.α) (hα' : X.α ≤ 1) (hT : 0 < T) (hj : 2*(j+1) ≤ J)
    (hh : X.h = 1/T/((J:ℝ)+1)) {r : ℝ} (hr : X.r₀ ≤ r) (hf : Rare X n j J T r p hj) :
    bound D X.L (gridKernel (ι := Fin n) (energy X.v X.L X.m) X.h J) (m * vol b k) (4*m) := by
  have hN : 0 < X.N := NeZero.pos _
  have hL : 0 < X.L := by unfold Par.L;have := h.side;positivity
  have ht := claim D hv.measurable hw h hd hT J
  have hf' := trace_rare h hv hd.pos hw hT hj hh hr hf
  have hfin := GridLower.gridPart_ne_top hv.measurable hL hT X.m J n
  have he (V) := (Finset.sum_le_sum fun π _ => ptrace_le D X W T J π V).trans (hf' V)
  have hh' := Sieve.longest_event hd.cal.bpos hp hd.fits
    hfin ht (atoms D hv.measurable hw J T) he
  have hn (π : Perm (Fin n)) : 0 ≤ longest π := Nat.cast_nonneg _
  have hk := isDominated_gridKernel (ι := Fin n) hv.measurable X.L (one_div_pos.mpr hT) X.m J
  rw [← hh] at hk
  have hn1 := mass_nn D X.L hk hn
  have hn2 := mass_nn Set.univ X.L hk (fun _ => zero_le_one)
  have hv' : 0 ≤ vol b k := by unfold vol;positivity
  rw [trace_total D hv.measurable hw h hα hα' hT hj hh,
    trace_mass D hv.measurable hw h hα hα' hT hj hh hn,
    grid_total hw h hv hα hα' hT hj hh,
    ← ENNReal.ofReal_mul (mass_nn D X.L hk (fun _ => zero_le_one)),
    ← ENNReal.ofReal_mul hn2,← ENNReal.ofReal_add hn1 (by positivity)] at hh'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh'

end Bulk.Pinned
