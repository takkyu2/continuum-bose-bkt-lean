module

public import Gas.Spot
public import BoseGas2D.Gas.ArmsCut

/-! # Open endpoints at a fixed displacement, before spatial integration -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Gauge

open RareArms Chessboard
open WaitUpper (tiltHeat)
open WaitLower (wt)

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {f : Plane → ℝ}

theorem opposite_periodic (hv : Measurable v) (h : ℝ) (m n p : ℕ) (hf : Measurable f)
    (hp : ∀ x u, f (x + period L u) = f x) :
    IdealRegion.IsLattice L (line (star (dyadicPow p (bent hv L h m n hf)))) := by
  have hh : ∀ Y, IdealRegion.IsLattice L ((dyadicPow p (bent hv L h m n hf)).val Y) := by
    induction p with
    | zero =>
      intro Y X u
      change wt v L h m Y * (∏ i, tiltHeat L h f (Y i) (X i + period L (u i))) =
        wt v L h m Y * (∏ i, tiltHeat L h f (Y i) (X i))
      simp only [tiltHeat,hp,LoopBounds.pheat_sub_add_period]
    | succ p ih =>
      intro Y X u
      rw [square,mul_val,mul_val]
      exact lintegral_congr fun U => by rw [ih U X u]
  intro X u
  refine lintegral_congr fun Y => ?_
  have he : avg (dyadicPow p (bent hv L h m n hf)) Y (fun i => X i + period L (u i)) =
      avg (dyadicPow p (bent hv L h m n hf)) Y X := by
    unfold avg
    congr 1
    exact Finset.sum_congr rfl (fun π _ => hh Y (X ∘ π) (u ∘ π))
  rw [avg_star,avg_star,he]

theorem pin (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m n p : ℕ)
    (hf : Measurable f) (x z : Plane) :
    let M := dyadicPow p (bent hv.measurable L (1/T/2^(p+1)) m (n+1) hf)
    E (f x - f (x+z)) * gridOpen v L T m (2^(p+1)-1) n 0 z ≤
      ((n+1:ℕ) : ℝ≥0∞) * ((∫⁻ Y, line M (Fin.cons x Y) ∂confM (boxM L) n) +
        ∫⁻ Y, line (star M) (Fin.cons (x+z) Y) ∂confM (boxM L) n) := by
  intro M
  rw [← gridOpen_translate hv hL hT m n _ x z, opened_power hv.measurable hL hT,
    square, mul_left_comm, ← lintegral_const_mul' _ _ (E_fin _)]
  have hm : Measurable (fun Y : Fin n → Plane => line M (Fin.cons x Y)) :=
    (line_measurable M).comp (WaitLower.measurable_consC n x)
  rw [← lintegral_add_left hm]
  refine mul_le_mul_right (lintegral_mono fun Y => ?_) _
  have ht (a b : Plane) :
      f a - f b = total f (Fin.cons (α := fun _ => Plane) a Y) - total f (Fin.cons b Y) := by
    simp [total,Fin.sum_univ_succ]
  rw [ht x (x+z)]
  exact mark ((related_bent hv.measurable L _ m (n+1) hf).pow p) (total_perm f) _ _

end BoseGas2D.Gas.Gauge
