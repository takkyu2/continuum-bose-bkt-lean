module

public import Bulk.PondRoot
public import Bulk.BasinTangent

/-! # The chemical shift for a nonlinear, deletion-Lipschitz position statistic -/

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

abbrev Score := (j : ℕ) → Vec Space j → ℝ

structure Fits (Y : Score) (f : Space → ℝ≥0∞) (witness : Space → Weight) : Prop where
  nonneg : ∀ {j} (P : Vec Space j), 0 ≤ Y j P
  meas : ∀ j, Measurable (Y j)
  sym : ∀ {j} (P : Vec Space j) (σ : Perm (Fin j)), Y j (P ∘ σ) = Y j P
  size : ∀ {j} (P : Vec Space j), Y j P ≤ (j:ℝ)
  step : ∀ {j} (P : Vec Space j) (p : Space), |Y (j+1) (put p P) - Y j P| ≤ 1
  roots : ∀ {j} (P : Vec Space (j+1)), ENNReal.ofReal (Y (j+1) P) ≤
    ∑ i, tests f witness i P

def shift (x a : ℝ) (Y : Score) (n : ℕ) (P : Vec Space n) := fac (n*x + a*Y n P)

variable {Y : Score}

lemma shift_reg (h : Fits Y f witness) (ha : 0 ≤ a) (hx : a ≤ x) :
    Regular (shift x a Y) (fac (x+a)) := by
  constructor
  · intro n
    unfold shift fac
    have := h.meas n
    fun_prop
  · intro n P σ
    simp only [shift,h.sym P σ]
  · intro n P p
    unfold shift fac
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp,Nat.cast_succ]
    nlinarith [(abs_le.mp (h.step P p)).1]
  · intro n P p
    unfold shift
    rw [fac_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp,Nat.cast_succ]
    nlinarith [(abs_le.mp (h.step P p)).2]

lemma shift_fin (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Fits Y f witness) (ha : 0 ≤ a) (x : ℝ) (n : ℕ) :
    mass v L (1/T) (shift x a Y n) ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (fac_fin (n*x+a*n))
    (show Surf.Z v L T n ≠ ∞ from ENNReal.ofReal_ne_top))
  rw [← stop_branch hv hL hT n]
  refine mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left ?_ _) _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.size P) ha)))

lemma shift_base (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (h : Fits Y f witness) (ha : 0 ≤ a) (x : ℝ) (n : ℕ) :
    fac (n*x) * Surf.Z v L T n ≤ mass v L (1/T) (shift x a Y n) := by
  rw [← stop_branch hv hL hT n]
  refine mul_le_mul_right (lintegral_mono fun P => mul_le_mul_left ?_ _) _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg ha (h.nonneg P))))

end Bulk.Reed
