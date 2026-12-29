module

public import Gas.AreaLoss
public import Gas.Travel
public import BoseGas2D.Gas.CutKernel

/-! # Reading a seam crossing on two physical configurations -/

@[expose] public section
noncomputable section
open MeasureTheory Equiv Finset

namespace BoseGas2D.Gas.Seam
open Planar RingTest Phase Choice Cut Test

variable {k n s : ℕ} [NeZero k] {u : ℝ}

def focus (k' : ℕ) (f : Vertex k) : Vertex k' := (f.1.val, f.2.val)

theorem focus_self (f : Vertex k) : focus k f = f := by simp [focus]

def observe (M d : ℕ) (f : Vertex k) (hs : 1 ≤ s) : Test M where
  z := 0
  jump {j} _ x y := smallAngle s * Seam.jump d (focus j f) x y
  still := by intro j _ x; simp [jump_zero]
  pay := loss
  meas := measurable_loss
  nonneg := loss_nonneg
  zero := by simp [loss,wave_zero]
  minimum := loss_min
  budget {j} _ := credit M s (focus j f) (edge d (focus j f) (smallAngle s)) (smallAngle s)
  pos := by intro j _ m; unfold credit; positivity
  valid := by
    intro j _ m g
    have hz (e : Edge j) : Phase.step 0 e = 0 := by rcases e with ⟨x,_|_⟩ <;> simp [Phase.step]
    have hh (c : Coins j M) : flux 0 (current m c) = 0 := by simp [flux,hz]
    simp only [hh,zero_add]
    exact payment (angle_le hs) ((angle_eq hs).trans_le (by norm_num)) m g

theorem observe_budget (M d : ℕ) (f : Vertex k) (hs : 1 ≤ s) :
    (observe M d f hs).budget (N := k) =
      credit M s f (edge d f (smallAngle s)) (smallAngle s) := by
  simp [observe,focus_self]

theorem site_shift (hu : 0 < u) (x : Plane) (w : Fin 2 → ℤ) :
    site k u (x + period (k * u) w) = site k u x := by
  have he (i : Fin 2) :
      squareOf u (x + period (k * u) w) i = squareOf u x i + k * w i := by
    simp only [squareOf,period,PiLp.add_apply]
    rw [show (x i + (k:ℝ)*u*w i)/u = x i / u + (((k:ℤ)*w i:ℤ):ℝ) by push_cast; field_simp,
      Int.floor_add_intCast]
  simp [site,boxClass,he]

variable {ι : Type} [Fintype ι]

def boxes (k : ℕ) (u : ℝ) (A : ι → Plane) : ι → Vertex k := fun i => site k u (A i)

theorem boxes_meas {S : Type*} [MeasurableSpace S] (u : ℝ)
    (G : (ι → Vertex k) → (ι → Vertex k) → S) :
    Measurable (fun p : (ι → Plane) × (ι → Plane) => G (boxes k u p.1) (boxes k u p.2)) := by
  have h : Measurable fun A : ι → Plane => fun i => squareOf u (A i) :=
    measurable_pi_iff.mpr fun i => (square_meas u).comp (measurable_pi_apply i)
  exact (measurable_of_countable (fun p : (ι → Fin 2 → ℤ) × (ι → Fin 2 → ℤ) =>
    G (fun i => boxClass k (p.1 i)) (fun i => boxClass k (p.2 i)))).comp
      ((h.comp measurable_fst).prodMk (h.comp measurable_snd))

def phase (u a : ℝ) (d : ℕ) (f : Vertex k) (A Y : ι → Plane) : ℝ :=
  a * ∑ i, Seam.jump d f (site k u (A i)) (site k u (Y i))

theorem phase_meas (u a : ℝ) (d : ℕ) (f : Vertex k) :
    Measurable (Function.uncurry (phase (ι := ι) u a d f)) :=
  boxes_meas u (fun A Y => a * ∑ i, Seam.jump d f (A i) (Y i))

theorem phase_self (u a : ℝ) (d : ℕ) (f : Vertex k) (A : ι → Plane) :
    phase u a d f A A = 0 := by simp [phase,jump_zero]

theorem phase_move (hu : 0 < u) (a : ℝ) (d : ℕ) (f : Vertex k) (g : Move n)
    (A Y : Fin n → Plane) :
    phase u a d f (move (k*u) g A) (move (k*u) g Y) = phase u a d f A Y := by
  simp only [phase,move,site_shift hu]
  exact congrArg (a * ·) (Equiv.sum_comp g.perm
    (fun i => Seam.jump d f (site k u (A i)) (site k u (Y i))))

theorem phase_total (hu : 0 < u) (a : ℝ) (d : ℕ) (f : Vertex k) (g : Move n)
    (A Y : Fin n → Plane) :
    phase u a d f A Y + phase u a d f Y (move (k*u) g A) =
      a * totalJump d f g.perm (boxes k u A) (boxes k u Y) := by
  simp only [phase,totalJump,pair,boxes,move,site_shift hu,sum_add_distrib,mul_add]

theorem phase_score (M d : ℕ) (f : Vertex k) (hs : 1 ≤ s) (A Y : ι → Plane) :
    (observe M d f hs).score k u (k*u) (fun i => squareOf u (A i)) Y -
      (∑ i, (observe M d f hs).coord (A i) / (k*u)) = phase u (smallAngle s) d f A Y := by
  simp [observe,score,route,coord,phase,site,focus_self,mul_sum]

end BoseGas2D.Gas.Seam
