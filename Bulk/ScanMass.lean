module

public import Bulk.ScanFee

/-! # The local endpoint integral is additive in the charge -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Scan

open MeasureTheory Classical Set Finset RareArms
open scoped ENNReal

variable {v : Space → ℝ≥0∞} {L T ρ R s h : ℝ} {m n j r : ℕ}
variable {k : ℕ} [NeZero k] {A δ ε : ℝ}
open VisitBound Metric

def mass (δ : ℝ) (b : Space) (F : Space → Space → ℝ≥0∞) :=
  ∫⁻ a in ball b 1, ∫⁻ z, kernel δ (z-a) * F a z

def M2 (F : Space → Space → ℝ≥0∞) := Measurable (Function.uncurry F)

lemma M2.sum {ι : Type} {S : Finset ι} {G : ι → Space → Space → ℝ≥0∞}
    (h : ∀ i, M2 (G i)) : M2 (fun a z => ∑ i ∈ S, G i a z) :=
  Finset.measurable_fun_sum S fun i _ => h i

lemma M2.row {F : Space → Space → ℝ≥0∞} (h : M2 F) (a : Space) : Measurable (F a) :=
  (show Measurable (Function.uncurry F) from h).comp (measurable_prodMk_left (x:=a))

lemma Fee.row (f : Fee L r) (w : Arm r) : M2 (f.cost w) :=
  f.meas.comp (measurable_prodMk_left (x:=w))

lemma mass_sum {ι : Type} (δ : ℝ) (b : Space) (S : Finset ι) (G : ι → Space → Space → ℝ≥0∞)
    (h : ∀ i, M2 (G i)) :
    mass δ b (fun a z => ∑ i ∈ S, G i a z) = ∑ i ∈ S, mass δ b (G i) := by
  have hm (i) : Measurable fun p : Space × Space => kernel δ (p.2-p.1) * G i p.1 p.2 :=
    ((meas_kernel δ).comp (measurable_snd.sub measurable_fst)).mul (h i)
  have he (a : Space) : ∫⁻ z, kernel δ (z-a) * ∑ i ∈ S, G i a z =
      ∑ i ∈ S, ∫⁻ z, kernel δ (z-a) * G i a z := by
    simp_rw [Finset.mul_sum]
    exact lintegral_finsetSum _ fun i _ =>
      ((meas_kernel δ).comp (measurable_id.sub_const a)).mul ((h i).row a)
  unfold mass
  simp_rw [he]
  exact lintegral_finsetSum _ fun i _ => (hm i).lintegral_prod_right'

lemma mass_bound {b : Space} {F G : Space → Space → ℝ≥0∞} {C : ℝ≥0∞} (hc : C ≠ ∞)
    (h : ∀ a ∈ ball b 1, ∀ z, F a z ≤ C * G a z) : mass δ b F ≤ C * mass δ b G := by
  unfold mass
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_ball fun a ha => ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun z => (mul_le_mul_right (h a ha z) _).trans_eq (mul_left_comm _ _ _)

end Bulk.Scan
