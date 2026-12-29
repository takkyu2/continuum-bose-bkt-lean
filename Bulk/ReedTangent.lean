module

public import Bulk.ReedShift

/-! # An exponential tangent in a finite tilted measure -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.Reed
open MeasureTheory Finset Kernel Limit LoopBounds Cove Bay Half Reef Shoal Filter Topology Lagoon Current Pond Basin
open scoped ENNReal Nat
variable {v : Space → ℝ≥0∞} {L T t s a b h c d ε D C x y z M A R : ℝ} {n m j k r : ℕ}
    {P Q : Vec Space n} {q p : Space} {hv : IsRepulsive v} {hL : 0 < L} {ht : 0 < t} {hT : 0 < T}
    {f g : Space → ℝ≥0∞} {witness : Space → Weight} {near : Space → Space → ℝ≥0∞}
    {U V B K α β H : ℝ≥0∞}
variable {Y : Score} {psi : Space → ℝ}

lemma tangent (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (R : ℝ≥0∞) :
    R + ENNReal.ofReal a * (ENNReal.ofReal x * R) ≤
      fac (a*(x-y)) * R + ENNReal.ofReal a * (ENNReal.ofReal y * R) := by
  have hh : 1 + a*x ≤ Real.exp (a*(x-y)) + a*y := by linarith [Real.add_one_le_exp (a*(x-y))]
  have he := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_mul ha,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ha] at he
  simpa only [add_mul,one_mul,mul_assoc,fac] using mul_le_mul_left he R

lemma compare {X Y : Vec Space n → ℝ} {W J : Law n} (ha : 0 ≤ a)
    (hX : Measurable X) (hY : Measurable Y) (hx : ∀ P, 0 ≤ X P) (hy : ∀ P, 0 ≤ Y P)
    (hw : Measurable W) (hj : Measurable J) (h : ∀ P, fac (a*(X P-Y P))*W P ≤ J P) :
    mean L W + ENNReal.ofReal a * mean L (fun P => ENNReal.ofReal (X P) * W P) ≤
      mean L J + ENNReal.ofReal a * mean L (fun P => ENNReal.ofReal (Y P) * W P) := by
  have hm : Measurable (fun P => ENNReal.ofReal (X P)*W P) := hX.ennreal_ofReal.mul hw
  have hn : Measurable (fun P => ENNReal.ofReal (Y P)*W P) := hY.ennreal_ofReal.mul hw
  rw [← mean_const L _ hm,← mean_const L _ hn,← mean_add L hw,← mean_add L hj]
  refine mul_le_mul_right (lintegral_mono fun P => ?_) _
  exact (tangent ha (hx P) (hy P) (W P)).trans (add_le_add (h P) le_rfl)

lemma upper {X : Vec Space n → ℝ} {W J : Law n} (ha : 0 < a)
    (hX : Measurable X) (hx : ∀ P, 0 ≤ X P) (hy : 0 ≤ y)
    (hw : Measurable W) (hj : Measurable J) (h : ∀ P, fac (a*(X P-y))*W P ≤ J P)
    (hW : mean L W ≠ ∞) (hJ : mean L J ≤ mean L W) :
    mean L (fun P => ENNReal.ofReal (X P) * W P) ≤ ENNReal.ofReal y * mean L W := by
  have he := compare (L:=L) ha.le hX (Y:=fun _ => y) measurable_const hx (fun _ => hy) hw hj h
  rw [mean_const L _ hw] at he
  exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_le_add_iff_left hW).mp (he.trans (add_le_add hJ le_rfl)))

lemma profit {Y : Vec Space n → ℝ} {W J : Law n} (ha : 0 ≤ a)
    (hY : Measurable Y) (hy : ∀ P, 0 ≤ Y P) (hx : 0 ≤ x)
    (hw : Measurable W) (hj : Measurable J) (h : ∀ P, fac (a*(x-Y P))*W P ≤ J P)
    (hW : mean L W ≠ ∞)
    (hY' : mean L (fun P => ENNReal.ofReal (Y P) * W P) ≤ ENNReal.ofReal x * mean L W) :
    mean L W ≤ mean L J := by
  have he := compare (L:=L) ha (X:=fun _ => x) measurable_const hY (fun _ => hx) hy hw hj h
  rw [mean_const L _ hw] at he
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW))).mp
    (he.trans (add_le_add le_rfl (mul_le_mul_right hY' _)))

end Bulk.Reed
