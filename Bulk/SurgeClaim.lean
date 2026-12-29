module

public import Bulk.SurgeToll
public import Bulk.TurnClaim

/-! # Closure of the exponential estimate under integration -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Surge

open MeasureTheory Set Classical Block Route Turn
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n N b m k : ℕ} {p : ℝ}

lemma levy_finite (b m t : ℕ) (p : ℝ) (U : Finset Point) : levy b m t p U ≠ ⊤ :=
  ENNReal.ofReal_ne_top

def Ruling (b m k : ℕ) (p : ℝ) (f : ProfileSum n N) :=
  (∑ π, f π ∅) * ENNReal.ofReal (stake b m k) ≤
    (∑ π, f π ∅ * ENNReal.ofReal (longest π)) +
      ∑ U ∈ (region b (height k)).powerset, levy b m k p U * ∑ π, f π (U.image (embed N))

lemma Ruling.sum {Ω : Type*} {s : Finset Ω} {f : Ω → ProfileSum n N}
    (h : ∀ a ∈ s, Ruling b m k p (f a)) :
    Ruling b m k p (fun π V => ∑ a ∈ s, f a π V) := by
  unfold Ruling at *
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at ht
  simp only [Finset.sum_mul]
  have hs (F : Ω → Perm (Fin n) → ℝ≥0∞) :
      (∑ π, ∑ a ∈ s, F a π) = ∑ a ∈ s, ∑ π, F a π := Finset.sum_comm
  simp_rw [hs]
  simp only [Finset.sum_mul] at ht
  have he : (∑ U ∈ (region b (height k)).powerset, levy b m k p U *
      ∑ a ∈ s, ∑ π, f a π (U.image (embed N))) =
      ∑ a ∈ s, ∑ U ∈ (region b (height k)).powerset, levy b m k p U *
        ∑ π, f a π (U.image (embed N)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rwa [he]

lemma Ruling.integral_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ProfileSum n N}
    (hm : ∀ π V, Measurable fun a => f a π V)
    (h : ∀ᵐ a ∂μ, Ruling b m k p (f a)) :
    Ruling b m k p (fun π V => ∫⁻ a, f a π V ∂μ) := by
  unfold Ruling at *
  have ht := lintegral_mono_ae h
  have hs (V) : Measurable fun a => ∑ π, f a π V :=
    Finset.measurable_fun_sum _ fun π _ => hm π V
  have hl (π : Perm (Fin n)) (_ : π ∈ Finset.univ) :
      Measurable fun a => f a π ∅ * ENNReal.ofReal (longest π) := (hm π ∅).mul_const _
  have hc (U : Finset Point) (_ : U ∈ (region b (height k)).powerset) :
      Measurable fun a => levy b m k p U * ∑ π, f a π (U.image (embed N)) :=
    (hs _).const_mul _
  rw [lintegral_mul_const _ (hs _),lintegral_finsetSum _ (fun π _ => hm π ∅),
    lintegral_add_left (Finset.measurable_fun_sum _ hl),lintegral_finsetSum _ hl,
    lintegral_finsetSum _ hc] at ht
  simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (levy_finite _ _ _ _ _),
    lintegral_finsetSum _ (fun π _ => hm π _)] at ht
  exact ht

lemma Ruling.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ProfileSum n N}
    (hm : ∀ π V, Measurable fun a => f a π V)
    (h : ∀ a, Ruling b m k p (f a)) :
    Ruling b m k p (fun π V => ∫⁻ a, f a π V ∂μ) :=
  Ruling.integral_ae hm (Filter.Eventually.of_forall h)

lemma Ruling.mul {f : ProfileSum n N} (h : Ruling b m k p f) (c : ℝ≥0∞) :
    Ruling b m k p (fun π V => c * f π V) := by
  unfold Ruling at *
  have hx := mul_le_mul_right h c
  rw [mul_add,← mul_assoc,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum] at hx
  simp_rw [mul_left_comm c (levy _ _ _ _ _),← mul_assoc] at hx
  simpa only [Finset.mul_sum, ← mul_assoc] using hx

end Bulk.Surge
