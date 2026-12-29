module

public import Bulk.FoyerInner

/-! # Closing the exterior comparison with the actual open kernels -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Foyer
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
open Atrium
variable {κ₀ : ℝ}


lemma slice (F : Loose ha v C R L h r s A H (b/3) q (Arcade.limit D)) (l : ℕ)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 0 < r) (hl : r ≤ L) (hu : u ≤ B) (hH : 0 < H) (hD : 0 ≤ D)
    (hm : Terms p c s C A H q η ε) (hκ : 0 < κ₀) (W : Finset (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :
    let M := Side.parcel (j:=j) v L h r s H b D l k W G
    let N := Portal.joint (j:=j) v L h r s H b D l k W G
    let J := test (j:=j) g p η κ₀ L h B r u H b D P₀ c k W
    (∑ π, Side.inner ha L W G σ Z X (fun τ P => J τ P * M τ P) π) * Atrium.volume B ≤
      ∑ π, Side.inner ha L W G σ Z X (sumCost (ENNReal.ofReal Atrium.count)
        (charge g n k j h H (b/3)) N M) π := by
  intro M N J
  have hu' : u ≤ s*√(duration h a) := by linarith only [hu,ht,hG.pos]
  have hn := hu'.trans F.ratio
  rw [Cabin.total ha] at hu'
  refine le_trans (mul_le_mul_left (sum_le_sum (s:=univ)
    fun π _ => lower F.toFit l Z X hu' hn hu hm.lo P₀ b D c g W p κ₀ π) _) ?_
  by_cases hd : Side.Ready L h r s H b D k W G σ Z X
  · rw [add_inner ha L W Z X _ _ (F:=N) (R:=M) (fun π => Portal.joint_meas F.meas ..)
      (fun π => Side.parcel_meas F.meas ..)]
    have ho := Portal.all F.toFit l hd
    simp only [M,Side.mass_eq F.toFit l hd]
    obtain ⟨τ,Q,he,hg⟩ := hd
    have hz : (spare σ k G).card ≤ n := le_trans (card_le_univ _) (by simp)
    have hx := Atrium.comparison (Arcade.room he hg.1) hD hG ht F l hr hl hH hz Z hm hκ
    have hh (x y : ℝ≥0∞) : x * (outer v L h l σ k G Z X * y) =
        outer v L h l σ k G Z X * (x*y) := mul_left_comm ..
    simp only [hh,← mul_sum]
    rw [← hh (charge g n k j h H (b/3))]
    exact compare_outer ho hx
  simp [Side.zero_eq ha v l hd]

end Bulk.Foyer
