module

public import Bulk.RatioSides
public import Bulk.RatioScalar

/-! # A quadratic inequality for three consecutive canonical partition functions -/

@[expose] public section
noncomputable section

open Equiv
namespace Bulk.AddOne

open MeasureTheory Finset BoseGas2D.Gas
open scoped ENNReal Nat
variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {M : S → S → ℝ≥0∞} {E : S → S → ℝ}

variable {f g : Stat}

lemma total_add (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (n : ℕ) (f g : Stat) (hf : ∀ m, Measurable (f m)) :
    total ν M E n (fun m b => f m b + g m b) = total ν M E n f + total ν M E n g := by
  rw [total,total,total,← mul_add,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  simp only [slice,mul_add]
  have hh : Measurable fun v => base M E π v * f (count π) (budget ν M E v) :=
    (base_meas hM hE π).mul ((hf _).comp (budget_meas hM hE))
  rw [lintegral_add_left hh]

lemma total_mul (n : ℕ) (c : ℝ) (f : Stat) :
    total ν M E n (fun m b => ENNReal.ofReal c * f m b) =
    ENNReal.ofReal c * total ν M E n f := by
  rw [total,total,mul_left_comm (ENNReal.ofReal c),Finset.mul_sum _ _ (ENNReal.ofReal c)]
  refine congrArg (_ * ·) (sum_congr rfl fun π _ => ?_)
  rw [slice,slice,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun v => mul_left_comm _ _ _

lemma total_const (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (n : ℕ) (c : ℝ) :
    total ν M E n (fun _ _ => ENNReal.ofReal c) = ENNReal.ofReal c * part ν M E n := by
  simpa only [mul_one,total_one hM hE] using total_mul (ν:=ν) (M:=M) (E:=E) n c (fun _ _ => 1)

theorem quadratic (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hs : ∀ x y, E x y = E y x)
    {D z : ℝ} (hz : 0 < z) (hD : 0 ≤ D) (n : ℕ)
    (hB : ∀ (v : Fin n → S) (u : Fin 1 → S),
      budget ν M E v ≤ budget ν M E (Sum.elim u v) + ENNReal.ofReal D)
    (hb : ∀ v : Fin (n+1) → S, ENNReal.ofReal z ≤ budget ν M E v ∧ budget ν M E v ≠ ∞)
    (a : ℝ) :
    ENNReal.ofReal (2*a) * part ν M E (n+1) ≤
      part ν M E n + ENNReal.ofReal (1/z) * part ν M E (n+1) +
      ENNReal.ofReal (a^2*(1+D/z)) * part ν M E (n+2) := by
  let f : Stat := fun m b => m * (b+ENNReal.ofReal D)⁻¹
  let g : Stat := fun m b => b * (m+1)⁻¹
  let e : Stat := fun _ _ => ENNReal.ofReal (1/z)
  let A := a^2*(1+D/z)
  let W : Stat := fun m b => f m b + e m b + ENNReal.ofReal A * g m b
  have h : total ν M E (n+1) (fun _ _ => ENNReal.ofReal (2*a)) ≤ total ν M E (n+1) W := by
    refine mul_le_mul_right (sum_le_sum fun π _ => ?_) _
    exact lintegral_mono fun v => mul_le_mul_right
      (tangent_pos (count_fin π) (hb v).2 hz (hb v).1 hD a) _
  have hf : ∀ m, Measurable (f m) := by intro m;unfold f;fun_prop
  rw [total_const hM hE] at h
  refine h.trans ?_
  unfold W
  rw [total_add hM hE _ (fun m b => f m b + e m b) (fun m b => ENNReal.ofReal A * g m b)
    (fun m => (hf m).add measurable_const),total_add hM hE _ f e hf,total_mul _ A g]
  unfold e
  rw [total_const hM hE]
  exact add_le_add (add_le_add (first hM hE hs n hB) le_rfl)
    (mul_le_mul_right (second hM hE hs (n+1)) _)

end Bulk.AddOne
