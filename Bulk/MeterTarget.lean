module

public import Bulk.MeterLaw

/-! # From the finite distribution to a bound for arbitrary sparse masks -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}


def off (S : Finset (Edge k)) (m : Mask k) := mark (∀ e ∈ S, m e = true)

lemma rate (hp : 0 ≤ p) (F : Finset (Vertex k)) {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    0 ≤ worstMean p F f := by
  refine le_csInf (nonempty_means hp F f) ?_
  rintro _ ⟨μ,_,rfl⟩
  exact integral_nonneg hf

lemma more (hp : 0 ≤ p) {G : Finset (Vertex k)} (h : F ⊆ G)
    {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) : worstMean p G f ≤ worstMean p F f := by
  refine le_csInf (nonempty_means hp F f) ?_
  rintro _ ⟨μ,hμ,rfl⟩
  exact PieceBounds.worstMean_le hf (μ:=μ)
    ⟨hμ.prob,fun S he => hμ.sparse S fun e hs hh => he e hs (h hh)⟩

lemma normalized (hv : UnitLaw v) (Y : Ω → Mask k)
    (hr : ∀ S : Finset (Edge k), (∀ e ∈ S, e.1 ∉ F) →
      avg v (fun i => off S (Y i)) ≤ p^S.card)
    {f : Mask k → ℝ} (hf : ∀ m, 0 ≤ f m) :
    worstMean p F f ≤ avg v (fun i => f (Y i)) := by
  rw [← integral hv Y]
  refine PieceBounds.worstMean_le hf ⟨law hv _,?_⟩
  intro S he
  rw [event hv]
  exact hr S he

end Bulk.Meter
