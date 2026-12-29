module

public import Bulk.WalkMesh

/-! # Passing from the marked mesh to a physical cycle event -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Walk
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


lemma cancel (g p f : ℕ) (hz : U ≠ ∞)
    (hw : U * wanted g p f ≤ (ENNReal.ofReal (p*vol g f)*U + V) +
      ENNReal.ofReal (p*vol g f)*U) :
    ENNReal.ofReal (p*vol g f)*U ≤ V := by
  let x := (p:ℝ)*vol g f
  have hx : 0 ≤ x := by unfold x vol;positivity
  have hp : ENNReal.ofReal x * U ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz
  have hh : wanted g p f = ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_add hx hx,← ENNReal.ofReal_add (by positivity) hx,wanted]
    congr 1
    unfold x
    ring
  rw [mul_comm U,hh,add_mul,add_mul] at hw
  exact (ENNReal.add_le_add_iff_left hp).mp ((ENNReal.add_le_add_iff_right hp).mp hw)

lemma limit (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (n g p f : ℕ)
    (hh : ∀ᶠ j in atTop,
      let z := sample hv hL T n j (fun _ _ => 1)
      let x := p*vol g f
      z*wanted g p f ≤ (ENNReal.ofReal x*z +
        ENNReal.ofReal n*sample hv hL T n j (fun π _ => giant x π)) + ENNReal.ofReal x*z) :
    ENNReal.ofReal (p*vol g f) * Surf.Z v L T n ≤
      ENNReal.ofReal n * Tide.trace hv hL hT (n:=n) (fun π _ => giant (p*vol g f) π) := by
  have hz := Quay.unit hv hL hT n
  have hg := Quay.physical hv hL hT (n:=n) (F:=fun π _ => giant (p*vol g f) π)
    (fun _ => measurable_const) (fun π _ => giant_le _ π)
  refine le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul hz (Or.inr ENNReal.ofReal_ne_top))
    (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [hh,hz.eventually (gt_mem_nhds (show Surf.Z v L T n < ∞ from
    ENNReal.ofReal_lt_top))] with j hj hj'
  exact cancel g p f (ne_of_lt hj') hj

end Bulk.Walk
