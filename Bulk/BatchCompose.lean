module

public import Bulk.BatchSeparate
public import Bulk.BatchTensor

/-! # Damping for two coupled families of middle points -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Batch

open MeasureTheory Set Classical
open scoped ENNReal
open BoseGas2D.Gas.Phase

open PieceBounds
variable {m n k : ℕ} {L r : ℝ}

def Controlled (z : Space) (L r : ℝ) (h : Rows k) (p : ℝ) :=
  Damp (Orbit L) (base L r h) (line z L) p

theorem compose {h : Rows k} (hh : Laws h) (e : Fin m ⊕ Fin n ≃ Fin k)
    {z : Space} {p q : ℝ} (hq : 0 ≤ q)
    (h₁ : ∀ y, base L r (h ∘ partB e) y ≠ 0 → Controlled z L r (block L r (h ∘ partA e) y) p)
    (h₂ : ∀ x, base L r (h ∘ partA e) x ≠ 0 → Controlled z L r (block L r (h ∘ partB e) x) q) :
    Controlled z L r h (p*q) := by
  intro g hg
  have hd : Weight (base L r (h ∘ partA e)) := ((hh.sub _).density L r).weight
  have he : Weight (base L r (h ∘ partB e)) := ((hh.sub _).density L r).weight
  have hb : Weight (base L r h) := (hh.density L r).weight
  let G (x : Sites m) (y : Sites n) := g (glue e x y)
  have hm : Measurable (Function.uncurry G) := hg.meas.comp (joins_meas e)
  have ha : ∀ y, Still (Orbit L) (fun x => G x y) := left_still e hg.still
  have hu (x : Sites m) : Probe (Orbit L) (G x) :=
    ⟨hg.meas.comp (measurable_glue e measurable_const measurable_id),right_still e hg.still x,
      fun _ => hg.small _⟩
  let D := joint (base L r (h ∘ partA e)) (base L r (h ∘ partB e)) (apart L r)
  have H : ‖flow D (fun u => line z L u.1 + line z L u.2) (Function.uncurry G)‖ ≤
      p*q*∫ u, D u := by
    refine (apart_cross m n L r).tensor hd he (line_meas _ _) (line_meas _ _) hm
      (fun x => (hu x).small) ha hq ?_ ?_
    · intro y hy
      have h' := h₁ y hy
      rw [Controlled,base_block] at h'
      exact h'
    · intro x hx
      have h' := h₂ x hx
      rw [Controlled,base_block'] at h'
      exact h' _ (hu x)
  have hJ : (∫ u, D u) = ∫ y, base L r h y := by
    rw [← int_join e hb.meas.stronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (base_join e h L r u).symm)
  rw [hJ] at H
  suffices heq : flow (base L r h) (line z L) g =
      flow D (fun u => line z L u.1 + line z L u.2) (Function.uncurry G) by rwa [heq]
  have ms : Measurable (fun x => (base L r h x:ℂ)*signal (line z L) g x) :=
    hb.meas.complex_ofReal.mul ((wave_continuous.measurable.comp (line_meas z L)).mul hg.meas)
  unfold flow
  rw [← int_join e ms.stronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [base_join]
  simp only [D,signal,joins,Function.uncurry,line_join,G]

end Bulk.Batch
