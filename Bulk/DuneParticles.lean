module

public import Bulk.DuneWidth

/-! # The price of a uniform occupation in a healing-length ball -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Dune
open MeasureTheory Metric Finset Filter Topology Kernel Limit LoopBounds Half Lagoon Inlet Rivulet Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {o : Space} {L T s t h a b c d ε R x y z : ℝ}
    {C D A H B δ θ α u d₀ : ℝ} {n j k m i q N : ℕ} {U V K M : ℝ≥0∞}

variable {Λ : ℝ}

def particles (d s : ℝ) := d*(Brook.radius s)^3

lemma peak (hs : 0 < s) : Bulk.heat s 0 = Bulk.heat 1 0 / (√s)^3 := by
  simpa using Brook.peak_val hs one_pos

def tariff (v : Space → ℝ≥0∞) (δ : ℝ) :=
  (Brook.G^2 * 64^3 * Bulk.heat 1 0 * strength v) / δ

lemma tariff_pos (hi : 0 < strength v) (hδ : 0 < δ) : 0 < tariff v δ := by
  have := Brook.G_pos
  have := Brook.peak_pos one_pos
  unfold tariff;positivity

variable (w : Size d T Λ s q)
include w

lemma Size.mass : 0 < particles d s := mul_pos w.density (pow_pos w.radius_pos 3)

lemma Size.units : particles d s * √d = (Brook.radius s * √d)^3 := by
  have he : (√d)^3 = d*√d := by rw [pow_succ,Real.sq_sqrt w.density.le]
  rw [particles,mul_pow,he];ring

lemma Size.mass_low : 1/√d ≤ particles d s := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr w.density),w.units]
  exact one_le_pow₀ ((Real.one_le_sqrt.mpr w.one).trans w.scales.2.1)

lemma Size.invoice (hδ : 0 < δ) (v : Space → ℝ≥0∞) (k : ℕ) :
    expense k s T v =
      ENNReal.ofReal (tariff v δ*(δ*(d*(1/T))*k)/particles d s) := by
  have hs := w.pos
  have ht := w.temp
  have hd := w.density
  have := Brook.G_pos
  have := Brook.peak_pos one_pos
  have := strength_nn v
  have hm := Real.sqrt_pos.mpr hs
  rw [expense,Brook.rate,peak hs,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    tariff,particles,Brook.radius]
  congr 1
  field_simp <;> ring

end Bulk.Dune
