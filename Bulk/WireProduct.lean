module

public import Bulk.WireProbe

/-! # Product estimate for simultaneous avoidance in a uniform routing -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Wire

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Real (log)
open Filter Topology

variable {E T P : Finset ι} {u : Perm ι → ℝ} {x δ : ℝ}

lemma UnitLaw.probe_le (hu : UnitLaw u) (ht : T ⊆ P) (hx : 0 ≤ x) (hd : 0 < δ)
    (h : avg u (returned P T) ≤ T.card * x) :
    avg u (charge P (probe P T x δ)) ≤ 0 := by
  rw [show charge P (probe P T x δ) =
      fun π => (returned P T π + T.card * δ)/(x+δ) - T.card from funext (charge_probe ht x δ)]
  simp only [div_eq_mul_inv]
  rw [avg_sub,avg_right,avg_add,hu.const,hu.const,← div_eq_mul_inv,sub_nonpos,
    div_le_iff₀ (by positivity)]
  linarith

lemma Entropy.probe_bound (he : Entropy P T u) (hu : UnitLaw u) (ht : T ⊆ P)
    (hx : 0 ≤ x) (hd : 0 < δ) (h : avg u (returned P T) ≤ T.card * x) :
    avg u (success P T) ^ 4 ≤ ((x+δ)/(1+δ))^T.card := by
  let m := avg u (success P T)
  rcases (show 0 ≤ m from hu.nonneg (success_nn _ _)).eq_or_lt with hm|hm
  · change m ^ 4 ≤ _
    rw [← hm]
    exact le_trans (by norm_num : (0:ℝ)^4 ≤ 0) (by positivity)
  have h1 := he _ (local_probe P T hx hd)
  rw [avg_gap] at h1
  simp_rw [score_probe ht] at h1
  rw [avg_right] at h1
  change m * _ + 4 * (m * log m) - m * _ ≤ 0 at h1
  have h2 := mul_nonpos_of_nonneg_of_nonpos hm.le (hu.probe_le ht hx hd h)
  have he' : T.card * log ((1+δ)/(x+δ)) + 4 * log m ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hm
    linarith only [h1,h2]
  change m ^ 4 ≤ _
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow,Real.log_div (by positivity) (by positivity)]
  rw [Real.log_div (by positivity) (by positivity)] at he'
  push_cast; linarith

theorem Entropy.power (he : Entropy P T u) (hu : UnitLaw u) (ht : T ⊆ P)
    (hx : 0 ≤ x) (h : avg u (returned P T) ≤ T.card * x) :
    avg u (success P T) ^ 4 ≤ x^T.card := by
  have hlim : Tendsto (fun r : ℝ => ((x+r)/(1+r))^T.card) (𝓝[>] 0) (𝓝 (x^T.card)) := by
    have hk : ContinuousAt (fun r : ℝ => ((x+r)/(1+r))^T.card) 0 := by fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using hk.continuousWithinAt (s := Set.Ioi 0)
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun _ hd => he.probe_bound hu ht hx hd h)

variable {V : Type*} {v : ι → V} {σ : Perm ι}

/-- With any two disjoint sets of pins, a first moment controls joint avoidance. -/
theorem UniformAt.avoidance (hw : UniformAt v u) (hu : UnitLaw u) (hf : Fixed v u σ)
    (hd : Disjoint E T) (hx : 0 ≤ x) (h : avg u (returned (E ∪ T) T) ≤ T.card * x) :
    avg u (avoid E T) ^ 4 ≤ x ^ T.card := by
  rw [avoid_eq hd]
  exact (hw.entropy hu hf Finset.subset_union_right).power hu Finset.subset_union_right hx h

theorem UniformAt.rare (hw : UniformAt v u) (hu : UnitLaw u) (hf : Fixed v u σ)
    (hd : Disjoint E T) (hx : 0 ≤ x) (h : avg u (returned (E ∪ T) T) ≤ T.card * x^4) :
    avg u (avoid E T) ≤ x ^ T.card := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm,pow_mul]
  exact hw.avoidance hu hf hd (by positivity) h

end Bulk.Wire
