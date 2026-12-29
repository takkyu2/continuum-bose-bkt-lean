module

public import Bulk.GaugeUpper

/-! # Comparison after summing over all assignments of the exits -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Gauge
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open Inward Cabin Canal Block Route
open Bay (Paths)
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u M q : ℝ}
    {n m j k l a p g c f : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {E : Paths m j} {ha : a+1 = (k+1)*(j+1)}
    {π σ τ : Perm (Fin n)} {G : Finset (Fin n)} {i : Fin n}
open Gate Sail Lane
variable {P Q : Paths n j} {W I J : Finset (Fin n)} {w' : Fin n}
open Estuary Yard Basin
open Cove (Vec)
open BoseGas2D.Gas (links pairSum pairSum_comp pairSum_sum_elim)
open BoseGas2D.Gas.LoopBounds (blocks blockNext blockKernel lintegral_pi_pi)
variable {X Y : Fin n → Space} {Z : Paths (spare σ k G).card j}
    {T₀ : G → Paths (k+1) j} {e : Aligned k W G σ π}
open Depot
variable {A₁ : G → Space} {O : Point → Space}
open Dial Side Bulk.Cubic
variable {P₀ : ℝ} {o : Space} {obs : Bulk.Test p}
variable [NeZero g] {p₀ : ℝ}


lemma slice (F : Loose ha v C R L h r s A H (b/3) q D) (l : ℕ)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 4*r < L) (hu : u ≤ B) (hm : Terms p c s C A H q η ε) (obs : Bulk.Test p)
    (hj : ∀ x y : Vertex g, obs.jump x y = 0) (W : Finset (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :
    let M := parcel (j:=j) v L h r s H b D l k W G
    let J := test (j:=j) g obs η L h B r u H b D P₀ c k W
    (∑ π, inner ha L W G σ Z X (fun τ P => J τ P * M τ P) π) ≤
      ∑ π, inner ha L W G σ Z X (fun τ P => pay obs L τ P * M τ P) π := by
  intro M J
  have hu' : u ≤ s*√(duration h a) := by linarith only [hu,ht,hG.pos]
  have hn := hu'.trans F.ratio
  rw [Cabin.total ha] at hu'
  refine le_trans (sum_le_sum (s:=univ)
    fun π _ => lower F.toFit l Z X hu' hn hu hm.lo P₀ b D c g W obs π) ?_
  refine le_trans ?_ (sum_le_sum (s:=univ) fun π _ => (upper F.toFit l Z X hr b D W obs π).le)
  by_cases hd : Side.Ready L h r s H b D k W G σ Z X
  · simp only [Side.mass_eq F.toFit l hd]
    obtain ⟨τ,Q,he,hg⟩ := hd
    have hx := hG.matching ht F l (he.valid hg.1) hm obs hj (exterior L obs.z σ k G Z X)
    have hh (x y : ℝ≥0∞) : x * (outer v L h l σ k G Z X * y) =
        outer v L h l σ k G Z X * (x*y) := mul_left_comm ..
    simp only [hh,← mul_sum]
    exact mul_le_mul_right hx _
  simp [Side.zero_eq ha v l hd]

end Bulk.Gauge
