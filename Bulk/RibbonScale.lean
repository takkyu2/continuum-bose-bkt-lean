module

public import Bulk.CutIntegral

/-! # Rescaling a tagged-length probe to the mass of the retained sample -/

@[expose] public section
noncomputable section
namespace Bulk.Ribbon
open Half
variable {f : ℝ → ℝ} {a b : ℝ}

def shrink (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (a*t)

def primitive (f : ℝ → ℝ) (r : ℝ) := ∫ t in (0:ℝ)..r, f t

lemma shrink_integral (a : ℝ) (f : ℝ → ℝ) :
    a * (∫ t in (0:ℝ)..1, shrink a f t) = primitive f a := by
  simpa only [smul_eq_mul,mul_zero,mul_one,primitive,shrink] using
    intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) f a

lemma shrink_probe (hf : Probe f) (ha : a ∈ Set.Icc (0:ℝ) 1) : Probe (shrink a f) := by
  refine ⟨by simp [shrink,hf.zero],?_⟩
  intro x y hx h hy
  have hs := hf.slope (mul_nonneg ha.1 hx) (mul_le_mul_of_nonneg_left h ha.1)
    (ha.2.trans' (mul_le_of_le_one_right ha.1 hy))
  refine ⟨hs.1,hs.2.trans ?_⟩
  rw [← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h) ha.2

lemma shrink_convex (hc : ConvexOn ℝ (Set.Icc 0 1) (fun t => t * f t))
    (ha : 0 < a) (hu : a ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t => t * shrink a f t) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy r s hr hs hrs
  have h (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : a*z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.le hz.1,(mul_le_of_le_one_right ha.le hz.2).trans hu⟩
  have ht := hc.2 (h x hx) (h y hy) hr hs hrs
  simp only [smul_eq_mul,shrink] at *
  rw [show r*(a*x)+s*(a*y) = a*(r*x+s*y) by ring] at ht
  apply le_of_mul_le_mul_left _ ha
  linarith

lemma primitive_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

lemma primitive_nonneg (hf : Probe f) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ primitive f a := by
  rw [← shrink_integral]
  exact mul_nonneg ha.1 (shrink_probe hf ha).integral_nonneg

lemma segment_le (hf : Probe f) (ha : 0 ≤ a) (hb : b ≤ 1) (h : a ≤ b) :
    0 ≤ primitive f b - primitive f a ∧ primitive f b - primitive f a ≤ b-a := by
  have h₁ := hf.monotone
  have hi (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      IntervalIntegrable f MeasureTheory.volume 0 x := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx.1]
    exact h₁.mono (Set.Icc_subset_Icc le_rfl hx.2)
  have h₂ : IntervalIntegrable f MeasureTheory.volume a b := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h]
    exact h₁.mono (Set.Icc_subset_Icc ha hb)
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a ⟨ha,h.trans hb⟩) h₂,
    add_sub_cancel_left]
  constructor
  · exact intervalIntegral.integral_nonneg h fun x hx =>
      hf.nonnegative (ha.trans hx.1) (hx.2.trans hb)
  have he : (∫ _ in a..b, (1:ℝ)) = b-a := by simp
  refine le_trans (intervalIntegral.integral_mono_on h h₂
    (continuous_const.intervalIntegrable _ _) ?_) he.le
  intro x hx
  have h₃ := (hf.slope (x:=0) le_rfl (ha.trans hx.1) (hx.2.trans hb)).2
  rw [hf.zero] at h₃
  linarith [hx.2]

lemma primitive_le (hf : Probe f) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) {e : ℝ} (he : 0 ≤ e) (h : a ≤ b + e) :
    primitive f a ≤ primitive f b + e := by
  rcases le_total a b with h'|h'
  · linarith [(segment_le hf ha.1 hb.2 h').1]
  linarith [(segment_le hf hb.1 ha.2 h').2]

end Bulk.Ribbon
