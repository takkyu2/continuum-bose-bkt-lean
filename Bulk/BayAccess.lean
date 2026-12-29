module

public import Bulk.BayWindow
public import Bulk.BayFade

/-! # Choosing a single nearby particle after all other paths are fixed -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Bay
open MeasureTheory Finset Kernel Limit LoopBounds
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b r ε x D z : ℝ} {n k i m j : ℕ} {c : ℝ≥0∞}
open Filter Topology
variable {A B h u w K θ α : ℝ} {p q X Y : Space}
open Cove ContactBound
variable {F W : Space → ℝ≥0∞}

structure Access (v : Space → ℝ≥0∞) (t : ℝ) (U : Space → ℝ) (F : Space → ℝ≥0∞) : Prop where
  meas : Measurable F
  unit : ∀ y, F y ≤ 1
  pos : ∀ y, 0 ≤ U y
  reach : ∀ y, F y ≠ 0 → ∃ b : Space, ‖y-b‖ ≤ 4*√t ∧ ∀ z, (v (z-b)).toReal ≤ U z

def yieldRate (v : Space → ℝ≥0∞) (R t : ℝ) :=
  ENNReal.ofReal (floorRate R / (t*√t)) * ENNReal.ofReal (strength v)

variable {R : ℝ} {U : Space → ℝ}

lemma near (hv : IsRepulsive v) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (ht : 1 ≤ t) (hs : 0 < s) (hst : s ≤ t) (hts : t/8 ≤ s)
    (hX : ‖p-X‖ ≤ 20*√t) :
    yieldRate v R t ≤ ∫⁻ y, walk s p y * v (y-X) := by
  have h₀ : 1 ≤ √t := Real.one_le_sqrt.mpr ht
  rw [yieldRate,strength,ENNReal.ofReal_toReal (finite_strength hv),
    ← lintegral_sub_right_eq_self v X,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases hy : ‖y-X‖ ≤ R
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (heat_floor hs hst hts ?_)) _
    have hb : ‖y-X‖ ≤ R*√t := hy.trans (le_mul_of_one_le_right
      ((norm_nonneg _).trans hy) h₀)
    have htri := norm_sub_le_norm_sub_add_norm_sub y X p
    rw [norm_sub_rev X p] at htri
    linarith
  rw [hr _ (lt_of_not_ge hy),mul_zero,mul_zero]

lemma comparison (hv : IsRepulsive v) (hr : ∀ x, R < ‖x‖ → v x = 0)
    (ht : 1 ≤ t) (hs : 0 < s) (hst : s ≤ t) (hts : t/8 ≤ s)
    (hF : Access v t U F) (p : Space) :
    ∃ G, Probe v G ∧ (∀ z, (G z).toReal ≤ U z) ∧
      yieldRate v R t * (∫⁻ y, walk s p y * F y) ≤
        (∫⁻ y, walk s p y * G y) + yieldRate v R t * ENNReal.ofReal (1/8) := by
  by_cases hl : ∃ y, F y ≠ 0 ∧ ‖y-p‖ < 16*√t
  · obtain ⟨y,hy,hp⟩ := hl
    obtain ⟨b,hb,hd⟩ := hF.reach y hy
    refine ⟨fun z => v (z-b),⟨hv.measurable.comp (measurable_id.sub measurable_const),
      b,fun _ => le_rfl⟩,hd,?_⟩
    have hm : (∫⁻ y, walk s p y * F y) ≤ 1 := by
      refine le_trans (b:=∫⁻ y, walk s p y) (lintegral_mono fun y => ?_) (walk_int hs p).le
      exact (mul_le_mul_right (hF.unit _) _).trans_eq (mul_one _)
    refine ((mul_le_mul_right hm _).trans_eq (mul_one _)).trans
      (le_add_right (near hv hr ht hs hst hts ?_))
    rw [norm_sub_rev y p] at hp
    linarith [norm_sub_le_norm_sub_add_norm_sub p y b]
  refine ⟨fun _ => 0,⟨measurable_const,0,fun _ => bot_le⟩,fun y => by simpa using hF.pos y,?_⟩
  exact le_add_left (mul_le_mul_right (far hs hst hF.unit
    (fun y hy => le_of_not_gt fun h => hl ⟨y,hy,h⟩)) _)

end Bulk.Bay
