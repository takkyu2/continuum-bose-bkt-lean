module

public import Bulk.ArcadeChange

/-! # The volume and overlap of the allowed target balls -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Atrium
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
open Avenue
variable {θ ζ y₀ J W₀ : ℝ}
open Bulk.Cubic
variable {P Q : ℝ} {o w₀ : Space}
variable [NeZero g] {u₁ u₂ : Vertex g} {e : Edge g}
variable {U₁ U₂ : Fin n → Space} {S : Finset G} {F : Fit ha v C R L h r s A H}
open Dial
variable {D₁ κ₀ : ℝ}
open Arcade


def window (B P : ℝ) (u : Vertex g) :=
  (Metric.ball (Dial.site P u) B).indicator (fun _ => (1:ℝ≥0∞))

omit [NeZero g] in
lemma measurable_window (B P : ℝ) (u : Vertex g) : Measurable (window B P u) :=
  measurable_const.indicator measurableSet_ball

lemma within (L : ℝ) (hx : x ∈ Metric.ball y B) : torusNorm L (x-y) < B := by
  have hh := Choice.torusNorm_le L (x-y) 0
  rw [period_zero,add_zero] at hh
  rw [Metric.mem_ball,dist_eq_norm] at hx
  exact hh.trans_lt hx

lemma far (hG : Grid g L B P) (he : u₁ ≠ u₂) :
    10*B ≤ torusNorm L (Dial.site P u₁-Dial.site P u₂) := by
  have hb := hG.pos
  exact le_trans (by linarith [hG.lo] : 10*B ≤ 10*P) (Avenue.far (hb.trans_le hG.lo)
    (by linarith [hG.large]) (by rw [pow_one,hG.fits]) (index_mem u₁) (index_mem u₂)
    (fun h => he (Rail.index_inj h)))

lemma one (hG : Grid g L B P) (z : Space) :
    (∑ w : Vertex g, window B P w z) ≤ 1 := by
  by_cases hh : ∃ u : Vertex g, z ∈ Metric.ball (Dial.site P u) B
  · obtain ⟨u,hu⟩ := hh
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · rw [window,Set.indicator_of_mem hu]
    intro w _ hw
    apply Set.indicator_of_notMem
    intro he
    have hh := within L (show Dial.site P w ∈ Metric.ball (Dial.site P u) (2*B) from by
      rw [Metric.mem_ball]
      have h₁ := Metric.mem_ball.mp hu
      have h₂ := Metric.mem_ball.mp he
      rw [dist_comm] at h₂
      linarith [dist_triangle (Dial.site P w) z (Dial.site P u)])
    linarith [far hG hw,hG.pos]
  push Not at hh
  simp [window,hh]

lemma size (hG : Grid g L B P) (u : Vertex g) :
    ∫⁻ z, window B P u z ∂box L = ENNReal.ofReal (B^3 * Spread.vol 1) := by
  have hs : Metric.ball (Dial.site P u) B ⊆ cell L :=
    (Metric.ball_subset_ball hG.lo).trans (Avenue.ball (hG.pos.trans_le hG.lo)
      (by rw [pow_one,hG.fits]) (index_mem u))
  unfold Half.box
  rw [window,lintegral_indicator measurableSet_ball,setLIntegral_const,one_mul,
    Measure.restrict_apply measurableSet_ball,Set.inter_eq_self_of_subset_left hs,
    Brook.ball_mass _ hG.pos]

def count := Road.packing 8 1

lemma seen (hG : Grid g L B P) (z : Space) :
    ((univ.filter fun w : Vertex g => torusNorm L (z - Dial.site P w) < 23*B).card:ℝ) ≤ count := by
  have hb := hG.pos
  have hp : Road.packing (8*B) B = count := by unfold count Road.packing;field_simp
  rw [← hp]
  refine Arcade.pack (L:=L) (b:=B) (R:=8*B) (U:=Dial.site P) (o:=z) ?_ ?_ hb (by linarith) (by linarith [hG.large])
  · intro i hi
    rw [Choice.torusNorm_sub_comm]
    linarith [(mem_filter.mp hi).2]
  exact fun i _ w _ hw => by linarith [far hG hw]

end Bulk.Atrium
