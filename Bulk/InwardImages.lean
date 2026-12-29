module

public import Bulk.PackingImages
public import Bulk.LoopBoundsBlocks
public import Bulk.HalfTorus

/-! # Translated heat-kernel packing at arbitrary separation scales -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Inward
open MeasureTheory Finset Kernel Limit LoopBounds Half Unfold Classical
open scoped ENNReal Nat
variable {ι : Type} {v : Space → ℝ≥0∞} {L T β t h r d b R A H B D C ε δ α η s u : ℝ}
    {n m j k l a p : ℕ} {x y z w : Space} {K V U : ℝ≥0∞}
    {hv : IsRepulsive v} {hL : 0 < L} {hT : 0 < T}
open Metric
variable {ζ : ℝ}

lemma unique_image {L : ℝ} (hL : 2*r < L) {z : Space} {u w : Fin 3 → ℤ}
    (hu : ‖z + period L u‖ ≤ r) (hw : ‖z + period L w‖ ≤ r) : u = w := by
  have hs : ‖period L (u - w)‖ ≤ 2*r := by
    rw [Unfold.period_sub, ← add_sub_add_left_eq_sub _ _ z]
    exact (norm_sub_le _ _).trans (by linarith)
  have : 0 < L := lt_of_le_of_lt (by linarith [norm_nonneg (z + period L u)]) hL
  funext i
  by_contra hi
  have hp : 1 ≤ |((u i - w i : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have he := (PiLp.norm_apply_le (period L (u - w)) i).trans hs
  simp only [period,Pi.sub_apply,WithLp.ofLp_toLp,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < L by linarith)] at he
  nlinarith

lemma translated [Fintype ι] (hL : 2*r < L) (ht : 0 < t) (hr : 0 < r)
    (htr : r ≤ √t) (hrζ : 2*r ≤ ζ) (e : ι → Space)
    (hsep : ∀ i k, i ≠ k → ζ < torusNorm L (e i - e k)) (x : Space) :
    ∑ i, ∑' u, ENNReal.ofReal (heat t (x-(e i + period L u))) ≤ ENNReal.ofReal (Packing.K / r^3) := by
  have he : (∑' p : ι × (Fin 3 → ℤ), ENNReal.ofReal (heat t (x-(e p.1 + period L p.2)))) =
      ∑ i, ∑' u, ENNReal.ofReal (heat t (x-(e i + period L u))) := by
    rw [ENNReal.tsum_prod (f := fun i u => ENNReal.ofReal (heat t (x-(e i + period L u)))),tsum_fintype]
  rw [← he]
  apply Packing.packing ht hr htr
  rintro ⟨i,u⟩ ⟨k,w⟩ hne
  refine Set.disjoint_left.mpr (fun y hi hk => ?_)
  simp only [mem_ball,dist_eq_norm] at hi hk
  by_cases he : i = k
  · subst k
    rw [show y - (x-(e i + period L u)) = y-x+e i+period L u by abel] at hi
    rw [show y - (x-(e i + period L w)) = y-x+e i+period L w by abel] at hk
    have h := unique_image hL hi.le hk.le
    exact hne (by rw [h])
  · have hh := Choice.torusNorm_le L (e i + period L u - (e k + period L w)) 0
    rw [period_zero,add_zero,Choice.torusNorm_sub_period] at hh
    have H := norm_sub_le (y - (x-(e i+period L u))) (y - (x-(e k+period L w)))
    rw [show y - (x-(e i+period L u)) - (y - (x-(e k+period L w))) =
      e i+period L u-(e k+period L w) by abel] at H
    linarith only [hsep i k he,hh,H,hi,hk,hrζ]


lemma sum_heat (hL : 2*r < L) (ht : 0 < t) (hr : 0 < r)
    (htr : r ≤ √t) (e : ι → Space) (S : Finset ι)
    (hs : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → 2*r < torusNorm L (e i - e k)) (x : Space) :
    ∑ i ∈ S, hop L t (e i) x ≤ ENNReal.ofReal (Packing.K / r^3) := by
  rw [← Finset.sum_attach]
  have hh := translated (ζ:=2*r) hL ht hr htr le_rfl (fun i : S => e i)
    (fun i j hij => hs i i.2 j j.2 (fun he => hij (Subtype.ext he))) x
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun i _ => ?_
  rw [hop,pheat,← Equiv.tsum_eq (Equiv.neg (Fin 3 → ℤ))]
  refine tsum_congr fun v => ?_
  simp only [Equiv.neg_apply,period_neg]
  rw [show x - e i + -period L v = x-(e i+period L v) by abel]

lemma top (ht : 0 < t) (hL : 2 * √t < L) :
    pheat L t 0 ≤ ENNReal.ofReal (Packing.K / (√t)^3) := by
  have he := sum_heat hL ht (Real.sqrt_pos.mpr ht) le_rfl (fun _ : Unit => 0) {()} (by simp) 0
  simpa [hop] using he

end Bulk.Inward
