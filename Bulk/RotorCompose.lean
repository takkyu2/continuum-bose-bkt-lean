module

public import Bulk.BatchSeparate
public import Bulk.RotorTensor

/-! # Consecutive batches of labels behind a hard exclusion -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Roll

open MeasureTheory Set Classical Batch PieceBounds
open scoped ENNReal

variable {m n k u v : ℕ} {L r p q : ℝ} {z : Space}

def Gauge (z : Space) (u : ℕ) (L r : ℝ) (h : Rows k) (p : ℝ) :=
  Pass z u (Orbit L) (base L r h) (line z L) p

lemma compose {h : Rows k} (hh : Laws h) (e : Fin m ⊕ Fin n ≃ Fin k)
    (hq : 0 ≤ q)
    (h₁ : ∀ y, base L r (h ∘ partB e) y ≠ 0 → Gauge z u L r (block L r (h ∘ partA e) y) p)
    (h₂ : ∀ x, base L r (h ∘ partA e) x ≠ 0 → Gauge z v L r (block L r (h ∘ partB e) x) q) :
    Gauge z (u+v) L r h (p*q) := by
  intro G hG
  have hd : Weight (base L r (h ∘ partA e)) := ((hh.sub _).density L r).weight
  have he : Weight (base L r (h ∘ partB e)) := ((hh.sub _).density L r).weight
  have hb : Weight (base L r h) := (hh.density L r).weight
  let D := joint (base L r (h ∘ partA e)) (base L r (h ∘ partB e)) (apart L r)
  let H := fun a : Sites m × Sites n => G (joins e a)
  have hf : Family z (u+v) (joined (Orbit L) (Orbit L)) D H := by
    obtain ⟨A,hA,hb'⟩ := hG.cap
    refine ⟨hG.meas.comp (((joins_meas e).comp measurable_fst).prodMk measurable_snd),
      ?_,fun _ _ => hG.nn _ _,⟨_,hA,fun _ _ => hb' _ _⟩,?_⟩
    · rintro ⟨x,y⟩ ⟨x',y'⟩ (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
      · change y = y' at h₂
        subst y'
        exact left_still e hG.still y _ _ h₁
      · change x = x' at h₁
        subst x'
        exact right_still e hG.still x _ _ h₂
    intro a ha
    exact hG.floor _ (by rw [base_join];exact ha)
  have hv : p*q*(∫ a, D a) ≤
      ∫ a, D a * H a (line z L a.1 + line z L a.2) := by
    refine tensor hd he (apart_cross m n L r) (line_meas _ _) (line_meas _ _) hq ?_ ?_ _ hf
    · intro y hy
      have h' := h₁ y hy
      rw [Gauge,base_block] at h'
      exact h'
    intro x hx
    have h' := h₂ x hx
    rw [Gauge,base_block'] at h'
    exact h'
  have hm : Measurable (fun a => base L r h a * G a (line z L a)) :=
    hb.meas.mul (hG.meas.comp (measurable_id.prodMk (line_meas _ _)))
  rw [← int_join e hb.meas.stronglyMeasurable,← int_join e hm.stronglyMeasurable]
  simp only [base_join]
  exact hv.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun a => by
    dsimp only [H,joins,D,Function.uncurry]
    rw [line_join]))

end Bulk.Roll
