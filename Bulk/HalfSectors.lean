module

public import Bulk.HalfMove
public import Bulk.CutEstimate

/-! # Removing the auxiliary colour assignment -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
open scoped ENNReal
namespace Bulk.Half

variable {S V : Type} [MeasurableSpace S] [Fintype V] [DecidableEq V] {n : ℕ}

structure Partition (ν : Measure S) (s : V → Set S) : Prop where
  meas : ∀ v, MeasurableSet (s v)
  law : ∃ C : Set S, MeasurableSet C ∧ ν.restrict C = ν ∧ ∀ x ∈ C, ∃! v, x ∈ s v

variable {ν : Measure S} [IsFiniteMeasure ν] {s : V → Set S}

omit [DecidableEq V] in
lemma sector_sum (hs : Partition ν s) {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
    ∑ v : Fin n → V, ∫⁻ X, f X ∂slice ν (s ∘ v) =
      ∫⁻ X, f X ∂Measure.pi fun _ => ν := by
  let B (v : Fin n → V) := Set.univ.pi (s ∘ v)
  have hb (v) : MeasurableSet (B v) := MeasurableSet.univ_pi fun i => hs.meas _
  let μ := Measure.pi (fun _ : Fin n => ν)
  have he (v : Fin n → V) : slice ν (s ∘ v) = μ.restrict (B v) := by
    unfold μ B
    rw [Measure.restrict_pi_pi]
    rfl
  simp_rw [he,← lintegral_indicator (hb _)]
  rw [← lintegral_finsetSum _ (fun v _ => hf.indicator (hb v))]
  apply lintegral_congr_ae
  obtain ⟨C,hC,hν,h⟩ := hs.law
  have hc : ∀ᵐ X ∂μ, ∀ i, X i ∈ C := by
    simpa only [slice,hν] using (in_slice ν (s:=fun _ : Fin n => C) fun _ => hC)
  filter_upwards [hc] with X hX
  choose v hv hv' using fun i => h (X i) (hX i)
  have hXv : X ∈ B v := fun i _ => hv i
  rw [sum_eq_single_of_mem v (mem_univ _) _,Set.indicator_of_mem hXv]
  intro w _ hw
  exact Set.indicator_of_notMem (fun (h : X ∈ B w) => hw (funext fun i => hv' i _ (h i (Set.mem_univ i)))) _

open Wire
variable {A : (Fin (n+1) → S) → ℝ≥0∞}
  {B : Perm (Fin (n+1)) → (Fin (n+1) → S) → ℝ≥0∞}
  {M : Fin (n+1) → Perm (Fin (n+1)) → (Fin (n+1) → S) → ℝ≥0∞}

variable {F : Perm (Fin (n+1)) → ℝ} {k : ℕ} {a₀ : ℝ}

lemma sector_bound (hf : Estimate F k a₀) (hs : Partition ν s) (v : Fin (n+1) → V)
    (hA : Measurable A) (hB : ∀ π, Measurable (B π)) (hM : ∀ i π, Measurable (M i π))
    (hperm : ∀ π i j Y, B π (Y ∘ swap i j) = B (π * swap i j) Y)
    (hl : ∀ π, Local (s ∘ v) A (B π) (fun i => M i π)) :
    k * (∑ π, ENNReal.ofReal (F π) * ∫⁻ Y, A Y * B π Y ∂slice ν (s ∘ v)) +
      3 * ((n+1:ℕ):ℝ≥0∞) * (∑ π, ∫⁻ Y, A Y * B π Y ∂slice ν (s ∘ v)) ≤
      (ENNReal.ofReal a₀ + Fintype.card V) * (∑ π, ∫⁻ Y, A Y * B π Y ∂slice ν (s ∘ v)) +
      3 * ∑ i, ∑ π, ∫⁻ Y, M i π Y ∂slice ν (s ∘ v) := by
  let w (π : Perm (Fin (n+1))) := ∫⁻ Y, A Y * B π Y ∂slice ν (s ∘ v)
  let D i π := ∫⁻ Y, M i π Y ∂slice ν (s ∘ v)
  have hi (i) : MeasurableSet ((s ∘ v) i) := hs.meas _
  have hd (i π) : w π ≤ D i π := by
    apply lintegral_mono_ae
    filter_upwards [in_slice ν hi] with Y hY
    exact (hl π i Y Y (hY i) (hY i) fun _ _ => rfl).1
  have he (i j) (h : v i = v j) (hne : i ≠ j) (π) :
      4 * w π ≤ w (π * swap i j) + 2 * D i π + D j π := by
    have hx := int_exchange ν hi hA (hB π) (fun i => hM i π) (hl π) hne (congrArg s h)
    simp_rw [hperm] at hx
    exact hx
  exact hf.bound v w D hd he

lemma midpoint_bound (hf : Estimate F k a₀) (hs : Partition ν s)
    (hA : Measurable A) (hB : ∀ π, Measurable (B π)) (hM : ∀ i π, Measurable (M i π))
    (hperm : ∀ π i j Y, B π (Y ∘ swap i j) = B (π * swap i j) Y)
    (hl : ∀ v : Fin (n+1) → V, ∀ π, Local (s ∘ v) A (B π) (fun i => M i π)) :
    k * (∑ π, ENNReal.ofReal (F π) * ∫⁻ Y, A Y * B π Y ∂Measure.pi fun _ => ν) +
      3 * ((n+1:ℕ):ℝ≥0∞) * (∑ π, ∫⁻ Y, A Y * B π Y ∂Measure.pi fun _ => ν) ≤
      (ENNReal.ofReal a₀ + Fintype.card V) * (∑ π, ∫⁻ Y, A Y * B π Y ∂Measure.pi fun _ => ν) +
      3 * ∑ i, ∑ π, ∫⁻ Y, M i π Y ∂Measure.pi fun _ => ν := by
  have h := sum_le_sum (s:=univ) fun v _ => sector_bound hf hs v hA hB hM hperm (hl v)
  have e₀ :
      ∑ v : Fin (n+1) → V, ∑ π, ∫⁻ Y, A Y * B π Y ∂slice ν (s ∘ v) =
      ∑ π, ∫⁻ Y, A Y * B π Y ∂Measure.pi fun _ => ν := by
    rw [sum_comm]
    exact sum_congr rfl fun π _ => sector_sum hs (hA.mul (hB π))
  have e₁ :
      ∑ v : Fin (n+1) → V, ∑ π, ENNReal.ofReal (F π) *
        ∫⁻ Y, A Y * B π Y ∂slice ν (s ∘ v) =
      ∑ π, ENNReal.ofReal (F π) * ∫⁻ Y, A Y * B π Y ∂Measure.pi fun _ => ν := by
    rw [sum_comm]
    exact sum_congr rfl fun π _ => by
      rw [← mul_sum,sector_sum hs (f:= fun Y => A Y * B π Y) (hA.mul (hB π))]
  have e₂ :
      ∑ v : Fin (n+1) → V, ∑ i, ∑ π, ∫⁻ Y, M i π Y ∂slice ν (s ∘ v) =
      ∑ i, ∑ π, ∫⁻ Y, M i π Y ∂Measure.pi fun _ => ν := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun π _ => sector_sum hs (hM i π)
  simpa only [sum_add_distrib,← mul_sum,e₀,e₁,e₂] using h

end Bulk.Half
