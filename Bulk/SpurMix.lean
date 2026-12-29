module

public import Bulk.MeterMerge
public import Bulk.SpurPlug

/-! # Assembling the two oriented cuts in a mixture of tables -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Meter
open MeasureTheory Wire Classical Finset Bulk.Cubic FlagMix
open scoped ENNReal
variable {Ω : Type} [Fintype Ω] {k : ℕ} [NeZero k] {w : Ω → ℝ≥0∞}
    {v : Ω → ℝ} {Y : Ω → Mask k} {F : Finset (Vertex k)} {p q : ℝ}
open Rail
variable {ι : Type} [Fintype ι] [DecidableEq ι] {π : Perm ι} {D : Ω → Board ι k}
    {M c : ℕ} {r : ℝ} {U V : ℝ≥0∞} {I S : Finset (Vertex k)}


theorem cuts (h : ∀ i, Bounded (D i) r) {u : Perm ι → ℝ≥0∞}
    (hw : ∀ σ, ∑ i, Rail.total (D i) σ = u σ) (hfin : ∀ σ, u σ ≠ ∞)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (ht : Route.Tail M c r q)
    (hk : V + ENNReal.ofReal q ≤ ENNReal.ofReal (p^4))
    (G : Ω → Perm ι → Vertex k → Prop) (F : Perm ι → Finset (Vertex k))
    (hs : ∀ i σ, Rail.total (D i) σ ≠ 0 → ∀ x, ¬G i σ x → Supply (D i) σ c x)
    (hr : ∀ σ, ∀ I : Finset (Vertex k), (∀ x ∈ I, x ∉ F σ) →
      (∑ i, if ∀ x ∈ I, G i σ x then Rail.total (D i) σ else 0) ≤ V^I.card * u σ)
    {x y : Vertex k} (hne : x ≠ y) {s : ℝ} (hs' : 0 < s) :
    (∑ σ, ENNReal.ofReal (worstMean p (F σ) (Spur.gain M s x y)) * u σ) ≤
      (∑ i, Spur.bill (D i) r x y) + ∑ i, Spur.bill (D i) r y x := by
  have hb (σ) := merge (f:=Spur.gain M s x y) (π:=σ) (w:=fun i => Rail.total (D i) σ) (F:=F σ) h
    ((hw σ).trans_ne (hfin σ)) hp hp' hq ht hk (fun i => G i σ)
    (fun i => hs i σ) (by rw [hw];exact hr σ) (fun _ => Spur.gain_nn)
  simp only [hw,pay] at hb
  refine le_trans (sum_le_sum (s:=univ) fun σ _ => hb σ) ?_
  rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Spur.collect (h i) hne hs' M

end Bulk.Meter
