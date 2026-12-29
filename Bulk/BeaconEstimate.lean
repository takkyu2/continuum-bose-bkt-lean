module

public import Bulk.BeaconSetup

/-! # Three nonnegative observables and their linear comparison -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Turn.Beacon
open MeasureTheory Set Classical Block Route Survive
open scoped ENNReal
open Bulk.Cubic (Vertex)

variable {n j J b m k N : ℕ} {X : Par} {p q ε η D H r : ℝ}


inductive Reading (N : ℕ)
  | count
  | pairs
  | flags (V : Finset (Vertex N))

abbrev Data (n N : ℕ) := Perm (Fin n) → Reading N → ℝ≥0∞

def gain (X : Par) (R : Setting) := R.B * ((1-R.η)*(fraction X/8))
def cost (X : Par) (R : Setting) := Braid.tax R.b R.m R.k R.ε X.K R.B
def factor (X : Par) (R : Setting) := R.B * X.K

def lossSum (R : Setting) (f : Data n N) :=
  ∑ U ∈ (region R.b R.k).powerset, toll R.b 1 R.k R.p U *
    ∑ π, f π (.flags (U.image (embed N)))

def Estimate (X : Par) (R : Setting) (f : Data n X.N) : Prop :=
  ENNReal.ofReal (gain X R) * (∑ π, f π .count) ≤
    (∑ π, f π .pairs) + ENNReal.ofReal (cost X R) * (∑ π, f π (.flags ∅)) +
      ENNReal.ofReal (factor X R) * lossSum R f

variable {R : Setting} {Ω : Type*}

lemma Estimate.sum {s : Finset Ω} {f : Ω → Data n X.N}
    (h : ∀ a ∈ s, Estimate X R (f a)) :
    Estimate X R (fun π i => ∑ a ∈ s, f a π i) := by
  unfold Estimate at *
  have hs (i : Reading X.N) : (∑ π, ∑ a ∈ s, f a π i) = ∑ a ∈ s, ∑ π, f a π i :=
    Finset.sum_comm
  have hc : lossSum R (fun π i => ∑ a ∈ s, f a π i) =
      (∑ a ∈ s, lossSum R (f a)) := by
    simp only [lossSum,hs,Finset.mul_sum]
    exact Finset.sum_comm
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at ht
  rwa [hc,hs,hs,hs]

lemma Estimate.mul {f : Data n X.N} (h : Estimate X R f) (c : ℝ≥0∞) :
    Estimate X R (fun π i => c * f π i) := by
  have hc : lossSum R (fun π i => c * f π i) = c * lossSum R f := by
    simp only [lossSum,← Finset.mul_sum,← mul_left_comm c]
  unfold Estimate at *
  rw [hc,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    mul_left_comm _ c,mul_left_comm (ENNReal.ofReal (cost X R)) c,
    mul_left_comm (ENNReal.ofReal (factor X R)) c,← mul_add,← mul_add]
  exact mul_le_mul_right h _

variable [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Data n X.N}

lemma Estimate.integral_ae (hm : ∀ π i, Measurable fun a => f a π i)
    (h : ∀ᵐ a ∂μ, Estimate X R (f a)) :
    Estimate X R (fun π i => ∫⁻ a, f a π i ∂μ) := by
  have hs (i) : Measurable fun a => ∑ π, f a π i :=
    Finset.measurable_fun_sum _ fun π _ => hm π i
  have ht (U : Finset Point) : Measurable fun a => toll R.b 1 R.k R.p U *
      ∑ π, f a π (.flags (U.image (embed X.N))) := (hs _).const_mul _
  have ha : Measurable fun a => (∑ π, f a π .pairs) +
      ENNReal.ofReal (cost X R) * (∑ π, f a π (.flags ∅)) :=
    (hs _).add ((hs _).const_mul _)
  unfold Estimate lossSum at *
  have h' := lintegral_mono_ae h
  rw [lintegral_add_left ha,lintegral_add_left (hs _)] at h'
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun U _ => ht U),lintegral_const_mul' _ _ (toll_finite _ _ _ _ _),
    lintegral_finsetSum _ (fun π _ => hm π _)] at h'
  exact h'

lemma Estimate.integral (hm : ∀ π i, Measurable fun a => f a π i)
    (h : ∀ a, Estimate X R (f a)) :
    Estimate X R (fun π i => ∫⁻ a, f a π i ∂μ) :=
  integral_ae hm (Filter.Eventually.of_forall h)

end Bulk.Turn.Beacon
