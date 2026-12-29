module

public import Gas.TubeEndpoint
import BoseGas2D.Gas.ColouringForms

/-! # Bounded multiplicity of regularly spaced joints on one segment -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Tube
open Disk Bath

variable {k : ℕ} {L t R D : ℝ}

def band (R : ℝ) := Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉

def codes (R : ℝ) := (Finset.univ : Finset Bool) ×ˢ band R ×ˢ band R ×ˢ band R

def bound (R : ℝ) := ((codes R).card:ℝ) + 1

lemma bound_pos (R : ℝ) : 0 < bound R := by unfold bound; positivity

lemma band_mem {i : ℤ} (hi : |(i : ℝ)| ≤ R) : i ∈ band R := by
  have h : |i| ≤ ⌈R⌉ := by exact_mod_cast hi.trans (Int.le_ceil R)
  exact Finset.mem_Icc.mpr (abs_le.mp h)

lemma reach_pos (ht : 0 < t) : 0 < reach t := by unfold reach radius; positivity

lemma code_mem (b : Bool) {p q u : ℤ} (hp : |(p:ℝ)| ≤ R) (hq : |(q:ℝ)| ≤ R) (hu : |(u:ℝ)| ≤ R) :
    (b,p,q,u) ∈ codes R := by
  simp only [codes,Finset.mem_product,Finset.mem_univ,true_and]
  exact ⟨band_mem hp,band_mem hq,band_mem hu⟩

lemma code_bound (s : Finset (Fin k)) (f : Fin k → Bool × ℤ × ℤ × ℤ)
    (h : ∀ i ∈ s, f i ∈ codes R) (hf : Function.Injective f) :
    (s.card:ℝ) ≤ bound R := by
  have hc := Finset.card_le_card_of_injOn f h hf.injOn
  exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)

lemma within_side (hL : 0 < L) (z : Plane) : torusNorm L z ≤ 2*L := by
  obtain ⟨u,hu⟩ := Colouring.exists_mem_cell hL z
  refine (Disk.torusNorm_le L z u).trans ?_
  nlinarith [LoopBounds.norm_sq_le_of_mem_cell hu,norm_nonneg (z+period L u)]

def line (x z : Plane) (k : ℕ) (i : Fin (k+1)) : Plane :=
  x + ((i.val:ℝ)/((k:ℝ)+1)) • z

lemma line_dist (x z : Plane) (i : Fin (k+1)) :
    ‖line x z k i - x‖ = ((i.val:ℝ)/((k:ℝ)+1)) * ‖z‖ := by
  rw [line,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]

lemma line_estimate {z : Plane} (hk : (k:ℝ) ≤ ‖z‖) (hk' : ‖z‖ ≤ (k:ℝ)+1)
    (x : Plane) (i : Fin (k+1)) :
    (i.val:ℝ)-1 ≤ ‖line x z k i - x‖ ∧ ‖line x z k i - x‖ ≤ (i.val:ℝ) := by
  have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [line_dist,div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) i.val)]
  · rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _)

lemma lift_small (hL : 1 ≤ L) (hR : 0 < R) {w x y : Plane}
    (hx : ‖x-w‖ ≤ 2*L) (hy : ‖y-w‖ ≤ 2*L)
    {u : W} (hu : ‖x-y+period L u‖ ≤ R) (a : Fin 2) : |(u a:ℝ)| ≤ R + 4 := by
  have h₁ : ‖period L u‖ ≤ R + 4*L := by
    have h := norm_sub_le (x-y+period L u) (x-y)
    rw [add_sub_cancel_left] at h
    have h' := triangle x w y
    rw [norm_sub_rev w y] at h'
    linarith
  have ha := (PiLp.norm_apply_le (period L u) a).trans h₁
  rw [Real.norm_eq_abs,Disk.period_apply,abs_mul,abs_of_pos (one_pos.trans_le hL)] at ha
  nlinarith

lemma nearest_index (hR : 0 < R) {a b : Plane} {i : ℕ} (hn : ‖a-b‖ ≤ R)
    (hi : (i:ℝ)-1 ≤ ‖b‖ ∧ ‖b‖ ≤ (i:ℝ)) :
    |(((i:ℤ)-⌊‖a‖⌋ : ℤ):ℝ)| ≤ R + 4 := by
  have hh := (abs_le.mp ((abs_norm_sub_norm_le a b).trans hn))
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ‖a‖, Int.lt_floor_add_one ‖a‖,hi.1,hi.2]

end BoseGas2D.Gas.Tube
