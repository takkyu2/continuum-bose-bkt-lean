module

public import Bulk.RibbonTrim

/-! # Extending selected heat times cannot increase the unrestricted free mass -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset
namespace Bulk.Ribbon
open scoped NNReal
variable {S ι : Type} [MeasurableSpace S] [DecidableEq ι] (G : Flow S)

  [Fintype ι] {π : Perm ι} {A : Finset ι} {i p : ι}

def weight (π : Perm ι) (t : ι → ℝ≥0) (A : Finset ι) :=
  ∫ X, route G π t A X ∂joint ι G.law

lemma weight_fixed (hi : i ∈ A) (he : π i = i) (t : ι → ℝ≥0) :
    weight G π t A = (∫ x, G.link (t i) x x ∂G.law) * weight G π t (A.erase i) := by
  have h := nice_route G π t A
  unfold weight
  rw [← integral_fresh G.law {i} h]
  simp_rw [fresh_one G.law i h,route_fixed G hi he,integral_mul_const]
  rw [integral_const_mul]

lemma weight_pool (hi : i ∈ A) (hp : π p = i) (hh : p ∈ A) (hn : p ≠ i) (t : ι → ℝ≥0) :
    weight G π t A = weight G (skip π i p) (pool t i p) (A.erase i) := by
  have h := nice_route G π t A
  unfold weight
  rw [← integral_fresh G.law {i} h]
  simp_rw [fresh_one G.law i h,route_skip G hi hp hh hn,integral_mul_const,G.join,
    route_pool G hh hn]

lemma weight_anti (h : invariant π A) {t s : ι → ℝ≥0} (ht : t ≤ s) :
    weight G π s A ≤ weight G π t A := by
  induction A using Finset.strongInductionOn generalizing π t s with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hA|⟨i,hi⟩
    · simp [hA,weight,route]
    let p := π.symm i
    have hp : π p = i := π.apply_symm_apply _
    have hh : p ∈ A := (h p).mp (by rwa [hp])
    have hg := skip_inv h hi hp
    have hl := erase_ssubset hi
    by_cases hn : p = i
    · have he : π i = i := by simpa [hn] using hp
      have ha : invariant π (A.erase i) := by
        rwa [skip,hn,show swap i i = (1 : Perm ι) from swap_self _,mul_one] at hg
      rw [weight_fixed G hi he s,weight_fixed G hi he t]
      exact mul_le_mul (G.close _ _ (ht i)) (ih _ hl ha ht)
        (integral_nonneg (route_nn _ _ _ _)) (integral_nonneg fun _ => G.nn _ _ _)
    rw [weight_pool G hi hp hh hn s,weight_pool G hi hp hh hn t]
    exact ih _ hl hg (pool_mono ht _ _)

end Bulk.Ribbon
