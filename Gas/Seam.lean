module

public import Gas.Segments

/-! # A defect pair and its phase response at all smaller scales -/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace BoseGas2D.Gas.Seam
open Planar RingTest Phase
variable {n : ℕ} [NeZero n]

def jump (d : ℕ) (f u v : Vertex n) : ℝ :=
  window d f.1 u.1 * (walk u.2 v.2 f.2 : ℝ)

def edge (d : ℕ) (f : Vertex n) (a : ℝ) (e : Edge n) : ℝ :=
  a * jump d f e.1 (target e)

theorem jump_zero (d : ℕ) (f u : Vertex n) : jump d f u u = 0 := by
  simp [jump,walk_const]

theorem difference (hn : 2 ≤ n) (d : ℕ) (f : Vertex n) (a : ℝ) (x : Vertex n) :
    curl (edge d f a) x =
      a * ((if x.1 = f.1 then 1 else 0) - if x.1 = f.1+d then 1 else 0) *
        if x.2 = f.2 then 1 else 0 := by
  simp only [curl,edge,jump,target,walk_const,Int.cast_zero,mul_zero,zero_add,sub_zero,
    walk_unit hn]
  have hw := congrArg (Int.cast : ℤ → ℝ) (window_step d f.1 x.1)
  push_cast at hw ⊢
  rw [← hw]
  ring

theorem signal (hn : 2 ≤ n) (f : Vertex n) (a : ℝ) {d l : ℕ}
    (hl : 8 * scale l < d) (hd : d ≤ n/2) :
    Signal l f a (readField (edge d f a)) := by
  have ne (x : Vertex n) (h : supDist x f ≤ 8 * scale l) :
      x.1 ≠ f.1 + (d : ZMod n) := by
    intro he
    rw [supDist_def,he,add_sub_cancel_left,exact_circ hd] at h
    omega
  have hc (x : Vertex n) :
      curl (readField (edge d f a)) x = ((curl (edge d f a) x : ℝ) : UnitAddCircle) := by
    simp [curl,readField,AddCircle.coe_add,AddCircle.coe_sub]
  constructor
  · rw [hc,difference hn]
    simp [ne f (by simp)]
  · intro x hx h
    rw [hc,difference hn]
    by_cases h1 : x.1 = f.1
    · have h2 : x.2 ≠ f.2 := fun h2 => hx (Prod.ext h1 h2)
      simp [h2]
    · simp [h1,ne x h]

def smallAngle (s : ℕ) : ℝ := 1 / (2 * √s)

theorem angle_le {s : ℕ} (hs : 1 ≤ s) : |smallAngle s| ≤ 1/2 := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1:ℝ) ≤ √s := by simpa using Real.sqrt_le_sqrt h
  rw [smallAngle,abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem angle_eq {s : ℕ} (hs : 1 ≤ s) : s * |smallAngle s|^2 = 1/4 := by
  have h : (0:ℝ) < s := by exact_mod_cast hs
  rw [smallAngle,sq_abs,div_pow,mul_pow,Real.sq_sqrt h.le]
  field_simp
  ring

theorem robust :
    ∃ (M : ℕ) (p : ℝ), 1 ≤ M ∧ 0 < p ∧ p < 1 ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ (s d : ℕ), 1 ≤ s → 8 * scale (s-1) < d → d ≤ n/2 →
        ∀ f : Vertex n, ∀ μ : Measure (Mask n), IsProbabilityMeasure μ → ErasureBound p μ →
          1/128 ≤ ∫ m, credit M s f (edge d f (smallAngle s)) (smallAngle s) m ∂μ := by
  obtain ⟨M,hM,p,η,hp,hp1,h⟩ := noise
  have hm : 1 ≤ M := Nat.pos_of_ne_zero hM.out
  refine ⟨M,p,hm,hp,hp1,fun n _ hn s d hs hl hd f μ _ hμ => ?_⟩
  refine payment_mean f _ (angle_le hs) (angle_eq hs) (fun l hi => ?_) (fun i => h n hn i f) μ hμ
  have := scale_mono (show l ≤ s-1 by omega)
  exact signal hn f _ (by omega) hd

end BoseGas2D.Gas.Seam
