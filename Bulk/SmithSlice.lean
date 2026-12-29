module

public import Bulk.SmithMass
public import Bulk.SmithTest
public import Bulk.SmithPhase

/-! # Lower bound on each fixed-exterior integral -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Smith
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
open Hearth Gauge
variable {V₁ V₂ : Finset Space} {ξ : ℝ}
variable [NeZero g]


lemma slice (F : Kiln.Plan ha v C R L h r s A H (b/3) M (capacity D) ε ξ q) (l : ℕ) (hd : 0 ≤ D)
    (hG : Dial.Grid g L B P₀) (ht : 45*B ≤ s*√(duration h a))
    (hr : 4*r < L) (hu : u ≤ B) (hm : Anvil.Terms p c s C A H q η δ) (obs : Bulk.Test p)
    (hj : ∀ x y : Vertex g, obs.jump x y = 0) (W I : Finset (Fin n))
    (Z : Paths (spare σ k G).card j) (X : G → Space) :
    let R := sliceMass (j:=j) v L h r s H b D ε l k W I G
    let J := test (j:=j) g obs η L h B r s u H b D ε P₀ (2*c) k W
    (∑ π, Side.inner ha L W G σ Z X (fun τ P => J τ P * R τ P) π) ≤
      ∑ π, Side.inner ha L W G σ Z X (fun τ P => pay obs L τ P * R τ P) π := by
  intro R₀ J
  have hu' : u ≤ s*√(duration h a) := by linarith only [hu,ht,hG.pos]
  have hn := hu'.trans F.ratio
  rw [Cabin.total ha] at hu'
  refine le_trans (sum_le_sum (s:=univ)
    fun π _ => Smith.lower F.toFit l Z X hu' hn hu hm.lo P₀ b D ε (2*c) g W I obs π) ?_
  refine le_trans ?_ (sum_le_sum (s:=univ) fun π _ => (Smith.upper F.toFit l Z X hr b D ε W I obs π).le)
  by_cases h₀ : ∃ τ Q, Witness L h r s H b D ε k W I G σ Z X τ Q
  · obtain ⟨τ,Q,h₀⟩ := h₀
    simp only [Smith.mass F.toFit l h₀]
    have he := Hearth.valid F.toFit (by linarith [F.guard.radius,F.reach])
      (by linarith [F.sep] : 0 < b) hd h₀.1 h₀.2.1.1 h₀.2.sub h₀.2.2.1.1
    have hx := Anvil.matching hG ht F l he hm obs hj (exterior L obs.z σ k G Z X)
    have hh (x y : ℝ≥0∞) : x * (outer v L h l σ k G Z X * y) =
        outer v L h l σ k G Z X * (x*y) := mul_left_comm ..
    simp only [hh,← mul_sum]
    exact mul_le_mul_right hx _
  simp [Smith.no_mass ha v l h₀]

end Bulk.Smith
