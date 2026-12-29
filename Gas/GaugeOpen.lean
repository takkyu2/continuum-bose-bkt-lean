module

public import Gas.Pin
public import BoseGas2D.Gas.GridLowerGeometry

/-! # Integrating both ends of an open path on an overlap of boxes -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge
open RareArms Chessboard

variable {v : ℝ → ℝ≥0∞} {L T F : ℝ} {f : Plane → ℝ} {k n : ℕ}

def marked (c : Fin 2 → ZMod k) (A : ConfKer (boxM L) n) : ℝ≥0∞ :=
  ∫⁻ X, boxCount L k {c} X * line A X ∂confM (boxM L) n

theorem endpoints (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m n p : ℕ)
    (hf : Measurable f) (hp : ∀ x u, f (x + period L u) = f x)
    (c d : Fin 2 → ZMod k) (z : Plane) (R : Set Plane) (hR : MeasurableSet R)
    (hr : ∀ x ∈ R, x ∈ cell L ∧ boxOf L k x = c ∧ boxOf L k (x+z) = d ∧ f x - f (x+z) = F) :
    let M := dyadicPow p (bent hv.measurable L (1/T/2^(p+1)) m (n+1) hf)
    volume R * (E F * gridOpen v L T m (2^(p+1)-1) n 0 z) ≤
      marked c M + marked d (star M) := by
  intro M
  let W (A : ConfKer (boxM L) (n+1)) (y : Plane) :=
    ∫⁻ Y, line A (Fin.cons y Y) ∂confM (boxM L) n
  have hm : Measurable (fun x => spot L c x * W M x) :=
    (measurable_spot L c).mul
      (Measurable.lintegral_prod_right' (f := fun q : Plane × (Fin n → Plane) =>
        line M (Fin.cons q.1 q.2)) ((line_measurable M).comp
        (Unfold.measurable_cons measurable_fst measurable_snd)))
  unfold marked
  rw [← tag_integral c M,← tag_translate hL d (star M)
    (opposite_periodic hv.measurable _ _ _ _ hf hp) z, ← mul_add,← lintegral_add_left hm,
    ← lintegral_const_mul' _ _ (by finiteness : ((n+1:ℕ):ℝ≥0∞) ≠ ⊤)]
  refine le_trans ?_ (lintegral_mono_set (show R ⊆ cell L from fun x hx => (hr x hx).1))
  rw [mul_comm,← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_mem hR).mono fun x hx => ?_)
  obtain ⟨_,hx1,hx2,hF⟩ := hr x hx
  simp only [spot,hx1,hx2,↓reduceIte,one_mul,← hF]
  exact pin hv hL hT m n p hf x z

end BoseGas2D.Gas.Gauge
